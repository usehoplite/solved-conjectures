# Lane Report: Dual-LP IS-Support Formulation of Universal Full FSQK

## Executive Summary

We investigated **Universal Full FSQK** ($\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$, which implies Small Quasi-Kernel $2|Q| \le |V|$) via its **Dual-LP Independent-Set Support Formulation** (Lane 35 Theorem 4):

```math
\mathrm{val}_{\mathrm{FSQK}}(D) \le \frac{1}{2}
\;\iff\;
\forall\text{ independent set } Q \subseteq V(D),\;
\forall w \in \Delta(Q),\;
\exists F \in \mathcal{Q}(D)\text{ with } w(F \cap Q) \le \frac{1}{2}.
```

**Key outcomes (all finite checks verified in exact `Fraction` arithmetic by `verify_all.py`):**

1. **Target 1 (Proved unconditionally, including digons):**
   - **Lemma 1 (Generalized Set-Pivot CL Lift):** For *any* independent set $S \subseteq V(D)$ and *any* $Q' \in \mathcal{Q}(D - N^+_D[S])$, $L_S(Q') := Q' \cup (S \setminus N^+_D(Q')) \in \mathcal{Q}(D)$ and $L_S(Q') \cap N^+_D(S) = \emptyset$.
   - **Corollary 1A (No-Heavy-IS-Cover) & Corollary 1B ($\chi_f > 2$ In-Cover Bound):** In any counterexample $(D, Q, w)$, every independent set $S \subseteq V \setminus Q$ satisfies $w(N^+_D(S) \cap Q) < 1/2$, and every in-cover $U \subseteq V \setminus Q$ of $Q$ satisfies $\chi_f(D[U]) > 2$ (yielding a 3-line proof of Full FSQK whenever $D[N^-_D(Q)]$ is bipartite).
   - **Theorem 1C (Unblocked 2-Step Set-Pivot Lift):** When $N^-_D(S) \subseteq N^{++}_D[S]$, $Q' \cup S \in \mathcal{Q}(D)$ avoids all of $(N^+_D(S) \cup N^{++}_D(S)) \cap Q$. Without unblockedness, the naive 2-step bound $w(N^{++}_D(S) \cap Q) < 1/2$ fails (and back-arcs from $Q'$ into $S$ can drop $s \in S$ and uncover 2-dominated sources in $Q$).
   - **Theorem 1D (Source-Free Residual Induction & Exact Obstruction):** Peeling sources $Z$ of $H_S = D - N^+_D[S]$ leaves a source-free core $H_S^*$ with $Q$-partition $Q = Q_{\mathrm{avoid}} \sqcup Q_{\mathrm{peel}} \sqcup Q_{\mathrm{rem}}$. Unpruned inductive lifting yields $w(L_S(Q') \cap Q) \le \frac{1}{2} + \frac{1}{2}(w(Q_{\mathrm{peel}}) - w(Q_{\mathrm{avoid}}))$, which fails whenever $w(Q_{\mathrm{peel}}) > w(Q_{\mathrm{avoid}})$ (e.g., on $\mathrm{Paley}_7^+$ every pivot gives $3/7 > 1/7$).
2. **Target 2 (Exact `Fraction` algorithmic refutations):**
   - A **6-vertex digon witness `G6_A5`** (uniform $w = (1/3, 1/3, 1/3)$ on $Q = \{3,4,5\}$) achieves exact weight **$2/3 > 1/2$** against **every** single-step set-pivot CL lift $L_S(Q')$ over **all** independent sets $S \subseteq V \setminus Q$ and **all** $Q' \in \mathcal{Q}(D - N^+_D[S])$, even with **optimal subset end-pruning** of $Q$ (`A5-pruned(opt-IS)`), thereby simultaneously refuting `A1a`, `A1b`, `A2`, `A3-peel`, and `A5-pruned` on general digraphs. Yet $\mathrm{val}_{\mathrm{FSQK}}(G_{6,A5}; Q) = 0$ directly via each singleton king $\{0\}, \{1\}, \{2\} \in \mathcal{Q}(D)$.
   - On **oriented** source-free digraphs, we give exact `Fraction` refutations for:
     - `A2` (greedy max-weight 2-ball CL + end-prune): **$5/9$** at $n = 5$;
     - `A1a` and `A1b` (greedy max-weight 1-ball single/IS-pivot CL + end-prune): **$5/9$** at $n = 6$;
     - `A4c` (exact 1-swap QK local search with optimal CL repair + end-prune): **$3/5$** at $n = 6$;
     - `A5-unpruned(opt-IS)` (optimal IS-pivot CL without end-pruning): **$4/7$** on $\mathrm{Paley}_7^+$ ($n = 14$, uniform $w$).
   - *Exploratory (unproved):* Oriented `A5-pruned(opt-IS)` survived C++17 SA up to $n = 11$ and circulant back-arc sweeps on $C_5(1,2)^+$, $\mathrm{Paley}_7^+$, $C_7(1,2,3)^+$; this is heuristic evidence only, not a proof.
3. **Target 3 (Exact worst-case dual weights $w^*$ & tightest $\mathrm{val}_{\mathrm{FSQK}}$):**
   - On IS-supported $H^+$ benchmarks: $\mathrm{Paley}_7^+ = 3/7$, regular $T_9^+ = 4/9$, SA-found $T_9^+ = 7/16$, SA-found $T_{10}^+ = 23/52$, 5-colorable $H_5^+ = 2/5$, and Lane 47's 21-vertex $C_7$ $(0,0,7)$ witness $= 2/7$.
   - Two oriented, source-free, in-domination-free, $\chi = 5$ digraphs (`G9_tight` at $n = 9$ and `G10_tight` at $n = 10$) achieve **exact $\mathrm{val}_{\mathrm{FSQK}}(D) = 1/2$**. Crucially, their worst-case dual weight $w^*$ is supported $(1/2, 1/2)$ on a **directed arc** (not an independent set), while **every** independent set $Q$ has $\mathrm{val}_{\mathrm{FSQK}}(D; Q) = 0$. They demonstrate tightness of $\mathrm{val}_{\mathrm{FSQK}} = 1/2$ in the unrestricted dual on $\chi = 5$, in-domination-free oriented digraphs, but do **not** settle the supremum of IS-supported $\mathrm{val}_{\mathrm{FSQK}}(D; Q)$ on that class.

---

## 1. Target 1 — Generalized Set-Pivot CL Lemma & Structural Reductions

### Lemma 1 (Generalized Set-Pivot Chvátal–Lovász Lift)
Let $D = (V, A)$ be any finite loopless digraph (digons allowed), let $S \subseteq V$ be any independent set, and let $Q' \in \mathcal{Q}(D - N^+_D[S])$. Define

```math
L_S(Q') := Q' \cup \bigl(S \setminus N^+_D(Q')\bigr).
```

Then $L_S(Q') \in \mathcal{Q}(D)$ and $L_S(Q') \cap N^+_D(S) = \emptyset$.

**Proof.** Set $S' := S \setminus N^+_D(Q')$.
1. *Independence:* $Q'$ is independent in $D - N^+_D[S]$ (hence in $D$), and $S' \subseteq S$ is independent. There are no arcs from $S'$ to $Q'$ because $Q' \subseteq V \setminus N^+_D[S]$, and no arcs from $Q'$ to $S'$ by definition of $S'$. Hence $L_S(Q') = Q' \cup S'$ is independent in $D$.
2. *2-Domination:* Every $v \in V \setminus N^+_D[S]$ is 2-dominated by $Q'$ in $D - N^+_D[S]$, hence in $D$. Every $s \in S'$ lies in $L_S(Q')$, and every $s \in S \setminus S'$ lies in $N^+_D(Q')$ (1-dominated by $Q'$). Every $y \in N^+_D(S)$ has an in-neighbor $s \in S$: if $s \in S'$ then $y \in N^+_D(S')$ (1-dominated by $L_S(Q')$); if $s \in S \setminus S'$ then $s \in N^+_D(Q')$, so $y \in N^+_D(N^+_D(Q'))$ (2-dominated by $Q'$). Thus $L_S(Q') \in \mathcal{Q}(D)$.
3. *Avoidance:* $Q' \cap N^+_D(S) = \emptyset$ by choice of $Q'$, and $S' \cap N^+_D(S) = \emptyset$ because $S$ is independent. $\square$

*Finite exact check (`verify_all.py` Suite 1):* Verified on all 64 loopless digraphs at $n = 3$ plus 200 random digraphs (oriented and digon-bearing) at $n \in \{5, 6, 7\}$, totaling **3,726 lifts** with 0 failures.

### Corollary 1A (No-Heavy-IS-Cover) and Corollary 1B (Fractional Chromatic In-Cover Bound)
Suppose $(D, Q, w)$ is a counterexample to the dual IS-support formulation of Full FSQK: $Q \subseteq V(D)$ is independent, $w \in \Delta(Q)$, and $w(F \cap Q) > 1/2$ for all $F \in \mathcal{Q}(D)$.

1. **Corollary 1A:** For every independent set $S \subseteq V \setminus Q$,
   ```math
   w\bigl(N^+_D(S) \cap Q\bigr) < \frac{1}{2}.
   ```
   *Proof.* By Chvátal–Lovász (1974), $D - N^+_D[S]$ has a quasi-kernel $Q'$. By Lemma 1, $F = L_S(Q') \in \mathcal{Q}(D)$ avoids $N^+_D(S) \cap Q$, so $\frac{1}{2} < w(F \cap Q) \le 1 - w(N^+_D(S) \cap Q)$. $\square$

2. **Corollary 1B:** For every **in-cover** $U \subseteq V \setminus Q$ of $Q$ (i.e., $Q \subseteq N^+_D(U)$; such a $U$ exists whenever $D$ is source-free, taking $U = N^-_D(Q)$),
   ```math
   \chi_f(D[U]) > 2.
   ```
   *Proof.* For each $q \in Q$, pick one in-neighbor $u(q) \in N^-_D(q) \cap U$, and push $w$ forward to $w' \in \Delta(U)$ via $w'(u) := \sum_{q : u(q) = u} w(q)$. For every independent set $S \subseteq U$, $N^+_D(S) \cap Q \supseteq \{q \in Q : u(q) \in S\}$, so $w'(S) \le w(N^+_D(S) \cap Q) < 1/2$ by Corollary 1A. By LP duality for fractional chromatic number,
   ```math
   \chi_f(D[U]) = \max_{\mu \in \Delta(U)} \frac{1}{\max_{S \in \mathcal{I}(D[U])} \mu(S)} \ge \frac{1}{\max_{S \in \mathcal{I}(D[U])} w'(S)} > 2. \quad \square
   ```
   In particular, $D[U]$ must contain an odd cycle; this gives an immediate 3-line proof of Full FSQK whenever $D[N^-_D(Q)]$ is bipartite (or has $\chi_f \le 2$).

### Theorem 1C (Unblocked 2-Step Lift) and Assessment of the 2-Step Extension
If an independent set $S \subseteq V \setminus Q$ is **unblocked** ($N^-_D(S) \subseteq N^{++}_D[S]$), then for every $Q' \in \mathcal{Q}(D - N^{++}_D[S])$, $F := Q' \cup S$ is unconditionally in $\mathcal{Q}(D)$ and avoids all of $(N^+_D(S) \cup N^{++}_D(S)) \cap Q$ (verified across **1,538 unblocked 2-balls** in `verify_all.py` Suite 1).

**Why the 2-step fractional-chromatic bound does NOT extend unconditionally:** When $N^-_D(S) \not\subseteq N^{++}_D[S]$, a vertex $x \in Q' \cap N^-_D(S)$ forces $s \in S \cap N^+_D(x)$ to drop out of $L_S(Q')$, which can leave vertices $q \in (N^{++}_D(s) \setminus N^+_D(S)) \cap Q$ at distance 3 from $x$ (uncovered unless $q \in Q'$). Consequently, $w(N^{++}_D(S) \cap Q) < 1/2$ is **not** forced in general (even on $\mathrm{Paley}_7^+$, every singleton $S = \{u\}$ has $w(N^{++}_D(u) \cap Q) = 4/7 > 1/2$ while unpruned $L_{\{u\}}(Q')$ still retains weight $4/7$).

### Theorem 1D (Source-Free Residual Induction & Exact Obstruction)
Given an independent set $S \subseteq V \setminus Q$, form $H_S := D - N^+_D[S]$ and iteratively peel all sources: while the current remainder has a nonempty set $Z$ of sources, add $Z$ to the forced set and remove $N^+[Z]$. This partitions $Q = Q_{\mathrm{avoid}} \sqcup Q_{\mathrm{peel}} \sqcup Q_{\mathrm{rem}}$ and leaves a source-free core $H_S^*$ containing $Q_{\mathrm{rem}}$.

- Every $q \in Q_{\mathrm{peel}}$ is a source at its peeling step, so it **must** appear in $Q'$ before lifting/pruning.
- If an inductive hypothesis on the source-free core $H_S^*$ supplies $Q^* \in \mathcal{Q}(H_S^*)$ with $w(Q^* \cap Q_{\mathrm{rem}}) \le \frac{1}{2} w(Q_{\mathrm{rem}})$, then lifting through the peeled layers and $S$ gives
  ```math
  w\bigl(L_S(Q') \cap Q\bigr) \le w(Q_{\mathrm{peel}}) + \frac{1}{2} w(Q_{\mathrm{rem}})
  = \frac{1}{2} + \frac{1}{2}\bigl(w(Q_{\mathrm{peel}}) - w(Q_{\mathrm{avoid}})\bigr).
  ```
- **Exact unpruned obstruction:** Residual induction without pruning closes the bound iff $w(Q_{\mathrm{peel}}) \le w(Q_{\mathrm{avoid}})$. On $\mathrm{Paley}_7^+$ with uniform $w = (1/7)^7$ and any pivot $u \in U$, $w(Q_{\mathrm{peel}}) = 3/7 > 1/7 = w(Q_{\mathrm{avoid}})$ (verified in `verify_all.py` Suite 1).
- **Exact pruned obstruction (digons):** Even if we allow **optimal subset end-pruning** of $Q$ after lifting $L_S(Q')$, back-arcs from $Q'$ into $S$ can eject $S$ from $L_S(Q')$ and lock $Q_{\mathrm{peel}}$ into $F$ so that no vertex of $Q_{\mathrm{peel}}$ can be pruned. Witness `G6_A5` below exhibits this simultaneously for *every* independent set $S \subseteq V \setminus Q$ and *every* $Q' \in \mathcal{Q}(H_S)$.

---

## 2. Target 2 — Constructive Algorithms & Exact Refutations

We tested the requested weighted-pivot CL and local-search algorithms:
- **A1a / A1b:** Greedy max-weight 1-ball single-vertex (`A1a`) or independent-set (`A1b`) pivot CL + end-prune $Q$.
- **A2:** Greedy max-weight 2-ball single-vertex pivot CL + end-prune $Q$.
- **A3-peel:** Source-peeling backward induction on $H_S = D - N^+_D[S]$ + end-prune $Q$.
- **A4c:** Exact 1-swap QK local search starting from $L_Q(Q')$ with optimal CL repair + end-prune $Q$.
- **A5-unpruned / A5-pruned (`opt-IS`):** Oracle minimum of $w(L_S(Q') \cap Q)$ over **all** nonempty independent sets $S \subseteq V \setminus Q$ and **all** $Q' \in \mathcal{Q}(D - N^+_D[S])$, without/with optimal subset end-pruning of $Q$.

### Summary of Exact `Fraction` Refutations (`verify_all.py` Suite 2)

| Algorithm(s) Refuted | Witness | $n$ | Class | $Q$ and $w \in \Delta(Q)$ | Exact Algo Value | True $\mathrm{val}(D; Q)$ |
| :--- | :--- | :---: | :--- | :--- | :---: | :---: |
| **A5-pruned(opt-IS)**, **A1a**, **A1b**, **A2**, **A3-peel** | `G6_A5` | 6 | sf, digons | $Q=\{3,4,5\}$, $w=(1/3,1/3,1/3)$ | **$2/3$** | $0$ |
| **A2** (2-ball CL + prune) | `A2_n5` | 5 | sf, oriented | $Q=\{3,4\}$, $w=(4/9,5/9)$ | **$5/9$** | $\le 1/2$ |
| **A1a** & **A1b** (1-ball CL + prune) | `A1_n6` | 6 | sf, oriented | $Q=\{3,4,5\}$, $w=(2/9,4/9,3/9)$ | **$5/9$** | $\le 1/2$ |
| **A4c** (exact 1-swap QK LS + prune) | `A4c_n6` | 6 | sf, oriented | $Q=\{3,4,5\}$, $w=(2/5,7/20,5/20)$ | **$3/5$** | $\le 1/2$ |
| **A5-unpruned(opt-IS)** | $\mathrm{Paley}_7^+$ | 14 | sf, oriented | $Q=\{7..13\}$, uniform $(1/7)^7$ | **$4/7$** | $3/7$ |

### Diagnosis of the Universal Digon CL Killer `G6_A5`
- Vertices: $U = \{0,1,2\}$ (a complete bidirected clique $K_3^{\leftrightarrow}$) and $Q = \{3,4,5\}$ (independent set).
- Arcs: $U \to Q$: $(0,4), (1,5), (2,3)$; $Q \to U$: $(3,1), (3,2), (4,2), (5,0), (5,1)$; plus all 6 arcs inside $K_3^{\leftrightarrow}$.
- Since $U$ is a clique, every nonempty independent set $S \subseteq U$ is a singleton $\{u\}$. For $u = 0$, $D - N^+_D[0] = \{3,5\}$ has unique QK $Q' = \{3,5\}$. Because $5 \to 0$, $0$ is ejected from $L_{\{0\}}(\{3,5\}) = \{3,5\}$, and neither $3$ nor $5$ can be pruned ($\{3\}$ fails to 2-dominate $4$, and $\{5\}$ fails to 2-dominate $3$). Symmetrically, $u = 1$ forces $\{3,4\}$ and $u = 2$ forces $\{4,5\}$. Thus **every** single-step IS-pivot CL lift plus optimal pruning has weight **$2/3$**.
- Yet each singleton $\{0\}, \{1\}, \{2\}$ is directly a valid quasi-kernel of `G6_A5` (e.g., $0 \to 4$, $0 \to 1 \to 5$, $0 \to 2 \to 3$), giving $\mathrm{val}_{\mathrm{FSQK}}(G_{6,A5}; Q) = 0$.

### Exploratory SA Status for Oriented `A5-pruned(opt-IS)` (Open)
In our C++17 SA runs (`sa_a5_oriented.cpp`, $n \le 11$) and circulant back-arc sweeps (`verify_target3_and_oriented_a5.py` on $C_5(1,2)^+$, $\mathrm{Paley}_7^+$, $C_7(1,2,3)^+$), **no oriented counterexample to `A5-pruned(opt-IS)` was found**. This is strictly heuristic evidence (limited to small $n$ and symmetric families), not a proof; whether oriented `A5-pruned(opt-IS)` always achieves $\le 1/2$ remains open.

---

## 3. Target 3 — Exact Worst-Case Dual Weights $w^*$ & Tightest $\mathrm{val}_{\mathrm{FSQK}}$

All primal-dual pairs below are verified with exact `Fraction` simplex arithmetic (`verify_all.py` Suite 3, `analyze_target3_and_a5.py`, `check_t10_and_a5_gadget.py`), confirming $\max_{w} \min_{F} w(F) = \min_{\mu} \max_{v} \Pr_{\mu}[v \in F]$.

### A. IS-Supported $H^+$ and Named Benchmarks

| Digraph | $n$ | $\lvert\mathcal{Q}(D)\rvert$ | Exact $\mathrm{val}_{\mathrm{FSQK}}(D)$ | Exact $\mathrm{val}_{\mathrm{FSQK}}(D; Q)$ | Structure of Worst Dual Weight $w^*_Q$ |
| :--- | :---: | :---: | :---: | :---: | :--- |
| $\mathrm{Paley}_7^+$ | 14 | 56 | $3/7$ ($\approx 0.42857$) | $3/7$ | Uniform $(1/7)^7$ on $Q$ |
| $\mathrm{RegT}_9^+ = C_9(1,2,3,4)^+$ | 18 | 144 | $4/9$ ($\approx 0.44444$) | $4/9$ | Uniform $(1/9)^9$ on $Q$ |
| SA-found $T_9^+$ | 18 | 152 | $7/16$ ($0.43750$) | $7/16$ | Non-uniform full support on $Q$ (denoms dividing $48$) |
| SA-found $T_{10}^+$ | 20 | 240 | $23/52$ ($\approx 0.44231$) | $23/52$ | Non-uniform full support on $Q$ (denoms dividing $104$) |
| 5-colorable $H_5^+$ (`5col_K22221^+`) | 18 | 288 | $2/5$ ($0.40000$) | $2/5$ | Uniform $(1/5)^5$ on 5-vertex sub-support $\{0,2,4,6,8\}$ |
| Lane 47 21v $C_7$ $(0,0,7)$ witness | 21 | — | $2/7$ ($\approx 0.28571$) | $2/7$ | Supported on $Q$ |

*(Note: The external sibling benchmarks `D_9`, `YK1`, and the specific `K_{2,2,2,2,1}^*` orientation from sibling workspaces were not present in this checkout's `scratch/` tree, so we evaluated our own SA-generated 5-colorable $H_5^+$ and tournament $T_9^+, T_{10}^+$ instances instead.)*

### B. Exact $\mathrm{val}_{\mathrm{FSQK}} = 1/2$ on Source-Free, Oriented, In-Domination-Free, $\chi = 5$ Digraphs (Non-IS Support!)

| Digraph | $n$ | $\lvert\mathcal{Q}(D)\rvert$ | Properties | Exact $\mathrm{val}_{\mathrm{FSQK}}(D)$ | Exact $w^*$ Support | $\max_{Q \text{ IS}} \mathrm{val}_{\mathrm{FSQK}}(D; Q)$ |
| :--- | :---: | :---: | :--- | :---: | :--- | :---: |
| `G9_tight` | 9 | 13 | sf, oriented, indom-free, $\chi = 5$ | **$1/2$** | $\{3, 8\}$ (arc $8 \to 3$), $w^* = (1/2, 1/2)$ | **$0$** |
| `G10_tight` | 10 | 16 | sf, oriented, indom-free, $\chi = 5$ | **$1/2$** | $\{6, 8\}$ (arc $6 \to 8$), $w^* = (1/2, 1/2)$ | **$0$** |

**Key distinction:** Both `G9_tight` and `G10_tight` saturate the unrestricted FSQK bound $\mathrm{val}_{\mathrm{FSQK}}(D) = 1/2$ despite being oriented, source-free, in-domination-free, and $\chi = 5$. However, their optimal dual weight $w^*$ puts mass $(1/2, 1/2)$ on a **directed arc** rather than an independent set, and in fact every independent set $Q$ is completely avoided by some quasi-kernel ($\mathrm{val}_{\mathrm{FSQK}}(D; Q) = 0$). Thus the supremum of **IS-supported** $\mathrm{val}_{\mathrm{FSQK}}(D; Q)$ over oriented, source-free, in-domination-free, $\chi \ge 5$ digraphs remains open (our highest observed IS-supported value is $4/9$ on $\mathrm{RegT}_9^+$, and $23/52$ on $T_{10}^+$).

---

## 4. Reproducibility & File Inventory

Run the complete exact-rational verification suite:
```bash
python3 scratch/sqk-lane-dual-is-weight/verify_all.py
```

- `sqk_exact.py`: Bitmask QK enumerator and exact `Fraction` primal-dual simplex solver.
- `verify_all.py`: Self-contained exact-`Fraction` verifier for Suite 1 (Target 1), Suite 2 (Target 2 refutations), and Suite 3 (Target 3 primal=dual values and weights).
- `analyze_target3_and_a5.py`, `check_t10_and_a5_gadget.py`, `verify_target3_and_oriented_a5.py`, `clean_witnesses.py`: Supporting exact LP and witness inspection scripts.
- `sa_target2_algos.cpp`, `sa_deep_target2.cpp`, `attack_a5_pruned.cpp`, `sa_a5_smooth.cpp`, `sa_a5_oriented.cpp`, `sa_target3_worst_w.cpp`, `sa_target3_harder.cpp`, `sa_target3_indomfree.cpp`: C++17 simulated-annealing search harnesses.
