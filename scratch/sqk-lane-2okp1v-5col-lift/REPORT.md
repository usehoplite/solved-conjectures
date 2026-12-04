# Lane 109 Report: Unconditional 2-OKP + Independent Set Lift (Case-1 5-Colorable Two Disjoint QKs) & Case-2 2-OKP + 1v Closures

**Scope & Conventions.** All digraphs $D = (V, A)$ are finite, loopless, and source-free ($\delta^-(D) \ge 1$), with **arbitrary digons and arbitrary sinks allowed**. A subdigraph $H$ is **out-kernel-perfect (OKP)** if every induced subdigraph $H' \subseteq H$ admits an out-kernel $\mathrm{OK}(H')$ (an independent set $K \subseteq V(H')$ with $V(H') \subseteq N^+_{H'}[K]$). A digraph is **2-OKP** if $V(D) = A_1 \sqcup A_2$ with $D[A_1], D[A_2]$ OKP (which includes all 4-colorable, 2-acyclic, planar, $\Delta^+ \le 2$, and $\Delta^- \le 2$ digraphs).

---

## 1. Theorem 1 — Unconditional 12-Line Constructive Case-1 2-OKP + Independent Set Two-Disjoint-QK Theorem

**Theorem 1 (Case-1 2-OKP + Independent Set Two Disjoint QKs & Full Integral SQK).**
*Let $D = (V, A)$ be a finite loopless source-free digraph (digons and arbitrary sinks allowed) admitting a partition $V = A_1 \sqcup A_2 \sqcup I$ such that $D[A_1]$ and $D[A_2]$ are OKP, $I$ is an independent set, and $H := D - I$ is source-free. Then $D$ admits **two disjoint quasi-kernels** $(Q_1^*, Q_2^{**})$ computable in polynomial time (given OKP oracles), and hence a quasi-kernel of size at most $\lfloor |V|/2 \rfloor$.*

### Complete 12-Line Proof

1. **Shift Step (Lane 104 Theorem 2).** Set $X := A_2 \setminus N^+_H(A_1)$, $\tilde{A}_1 := A_1 \cup X$, and $\tilde{A}_2 := A_2 \setminus X = A_2 \cap N^+_H(A_1)$.
   - There are no arcs from $A_1$ to $X$, so $D[\tilde{A}_1]$ is OKP: for any induced $S \subseteq \tilde{A}_1$, taking $K_X := \mathrm{OK}(D[S \cap X])$ first and $K_1 := \mathrm{OK}(D[(S \cap A_1) \setminus N^+_D(K_X)])$ second gives an out-kernel $K_X \cup K_1$ of $D[S]$.
   - $D[\tilde{A}_2] \subseteq D[A_2]$ is OKP, and every $y \in \tilde{A}_2$ has an $H$-in-neighbor in $A_1 \subseteq \tilde{A}_1$.
2. **Partition of $\tilde{A}_1$.** Set $U := \tilde{A}_1 \setminus N^+_H(\tilde{A}_2)$ and $B_1 := \tilde{A}_1 \setminus U = \tilde{A}_1 \cap N^+_H(\tilde{A}_2)$. Then there are no arcs from $\tilde{A}_2$ to $U$, and every $b \in B_1$ has an $H$-in-neighbor in $\tilde{A}_2$.
3. **First Quasi-Kernel $Q_1^*$.** Define
   ```math
   R_1 := \{r \in I : N^-_D(r) \cap (U \cup \tilde{A}_2) = \emptyset\}.
   ```
   Since $D$ is source-free and $I$ is independent, every $r \in I$ has an in-neighbor in $V(H) = (U \cup \tilde{A}_2) \sqcup B_1$; hence every $r \in R_1$ has an in-neighbor in $B_1$ and no in-neighbors in $U \cup \tilde{A}_2$. Set:
   - $K_U^* := \mathrm{OK}(D[U \setminus N^+_D(R_1)])$,
   - $K_{W'}^* := \mathrm{OK}(D[\tilde{A}_2 \setminus (N^+_D(R_1) \cup N^+_D(K_U^*))])$,
   - $Q_1^* := R_1 \cup K_U^* \cup K_{W'}^*$.
   - *Independence of $Q_1^*$:* $R_1 \subseteq I$, $K_U^* \subseteq U$, $K_{W'}^* \subseteq \tilde{A}_2$ are each independent; no arcs go from $U \cup \tilde{A}_2$ to $R_1$ (definition of $R_1$); no arcs go from $R_1$ to $K_U^* \cup K_{W'}^*$ (by deletion of $N^+_D(R_1)$); no arcs go from $\tilde{A}_2$ to $U$ (definition of $U$); and no arcs go from $K_U^*$ to $K_{W'}^*$ (by deletion of $N^+_D(K_U^*)$).
   - *2-Domination by $Q_1^*$:* $R_1 \cup U \cup \tilde{A}_2 \subseteq N^+_D[Q_1^*]$. Every $b \in B_1$ has an in-neighbor in $\tilde{A}_2 \subseteq N^+_D[Q_1^*]$, and every $r \in I \setminus R_1$ has an in-neighbor in $U \cup \tilde{A}_2 \subseteq N^+_D[Q_1^*]$. Thus $Q_1^*$ is a valid quasi-kernel of $D$. (Notice that $Q_1^*$ **never uses** source-freeness of $H$!)
4. **Second Quasi-Kernel $Q_2^{**}$ (Disjoint from $Q_1^*$).** Set:
   - $B_1^{**} := \tilde{A}_1 \setminus K_U^*$ (note $B_1 \subseteq B_1^{**}$ since $K_U^* \subseteq U = \tilde{A}_1 \setminus B_1$),
   - $Y_0^{**} := \tilde{A}_2 \setminus N^+_H(B_1^{**})$.
     Every $y \in Y_0^{**} \subseteq \tilde{A}_2$ has an $H$-in-neighbor in $\tilde{A}_1 = K_U^* \sqcup B_1^{**}$; since $y \notin N^+_H(B_1^{**})$, $y \in N^+_H(K_U^*)$, so $y \notin K_{W'}^*$. Hence **$Y_0^{**} \cap K_{W'}^* = \emptyset$**.
   - $R_2^{**} := \{r \in I \setminus R_1 : N^-_D(r) \cap (Y_0^{**} \cup B_1^{**}) = \emptyset\}$,
   - $K_{Y_0}^{**} := \mathrm{OK}(D[Y_0^{**} \setminus N^+_D(R_2^{**})])$,
   - $K_{B_1}^{**} := \mathrm{OK}(D[B_1^{**} \setminus (N^+_D(R_2^{**}) \cup N^+_D(K_{Y_0}^{**}))])$,
   - $Q_2^{**} := R_2^{**} \cup K_{Y_0}^{**} \cup K_{B_1}^{**}$.
   - *Disjointness:* $R_2^{**} \subseteq I \setminus R_1$, $K_{Y_0}^{**} \subseteq Y_0^{**} \subseteq \tilde{A}_2 \setminus K_{W'}^*$, and $K_{B_1}^{**} \subseteq B_1^{**} = \tilde{A}_1 \setminus K_U^*$. Thus **$Q_1^* \cap Q_2^{**} = \emptyset$**.
   - *Independence of $Q_2^{**}$:* $R_2^{**}, K_{Y_0}^{**}, K_{B_1}^{**}$ are each independent; no arcs go from $Y_0^{**} \cup B_1^{**}$ to $R_2^{**}$ (definition of $R_2^{**}$); no arcs go from $R_2^{**}$ to $K_{Y_0}^{**} \cup K_{B_1}^{**}$ (deletion of $N^+_D(R_2^{**})$); no arcs go from $B_1^{**}$ to $Y_0^{**}$ (definition of $Y_0^{**}$); and no arcs go from $K_{Y_0}^{**}$ to $K_{B_1}^{**}$ (deletion of $N^+_D(K_{Y_0}^{**})$).
   - *2-Domination by $Q_2^{**}$:* $R_2^{**} \cup Y_0^{**} \cup B_1^{**} \subseteq N^+_D[Q_2^{**}]$.
     - Every $r \in R_1$ has an in-neighbor in $B_1 \subseteq B_1^{**} \subseteq N^+_D[Q_2^{**}]$.
     - Every $r \in (I \setminus R_1) \setminus R_2^{**}$ has an in-neighbor in $Y_0^{**} \cup B_1^{**} \subseteq N^+_D[Q_2^{**}]$.
     - Every $y \in \tilde{A}_2 \setminus Y_0^{**}$ has an $H$-in-neighbor in $B_1^{**} \subseteq N^+_D[Q_2^{**}]$.
     - Every $k \in K_U^* \subseteq U$ has an $H$-in-neighbor (since $H$ is source-free), which cannot lie in $\tilde{A}_2$ (as $k \in U$) or in $K_U^*$ (as $K_U^*$ is independent), hence lies in $\tilde{A}_1 \setminus K_U^* = B_1^{**} \subseteq N^+_D[Q_2^{**}]$.
   Thus $Q_1^*, Q_2^{**}$ are two disjoint quasi-kernels of $D$, so $\min(|Q_1^*|, |Q_2^{**}|) \le \lfloor |V|/2 \rfloor$. $\blacksquare$

### Immediate Corollaries & Generalized Case-2 Extension

- **Corollary 1A (Case-1 5-Colorable Digraphs).** Every source-free 5-colorable digraph $D = C_1 \sqcup \dots \sqcup C_5$ for which at least one color class $C_i$ has $D - C_i$ source-free (equivalently, $\{c \in \{1,\dots,5\} : \exists v \in V(D),\, N^-_D(v) \subseteq C_c\} \neq \{1,2,3,4,5\}$) admits **two disjoint quasi-kernels** and **Full Integral SQK** ($|Q| \le \lfloor n/2 \rfloor$).
- **Corollary 1B (Case-1 2-Acyclic + IS & Case-1 Planar + IS).** Every source-free 2-acyclic + independent set or planar + independent set digraph with $D - I$ source-free admits **two disjoint quasi-kernels** and **Full Integral SQK**.
- **Corollary 1C (Unified Lane 106 Theorem 3).** Setting $|I| = 1$ recovers Lane 106 Theorem 3 (Case-1 2-OKP + 1v) in a single 12-line construction with zero subcase splits.
- **Theorem 1' (Exact Case-2 Extension Criterion).** Even when $S_I := \mathrm{Src}(D - I) \neq \emptyset$:
  1. $Q_1^*$ is **always** a valid quasi-kernel of $D$;
  2. $Q_2^{**}$ is **always** independent, disjoint from $Q_1^*$, and 2-dominates $V(D) \setminus (K_U^* \cap S_I)$;
  3. $(Q_1^*, Q_2^{**})$ are **two disjoint quasi-kernels of $D$** whenever every $s \in S_I$ has an in-neighbor in $R_1 \cup R_2^{**} \cup N^+_D(Q_2^{**})$ (in particular, whenever $S_I \subseteq N^+_D(R_1)$).
  *Proof:* In Step 4 above, the only step using source-freeness of $H$ was for $k \in K_U^* \cap S_I$. If $k$ has an in-neighbor in $R_1$, then $k \notin U \setminus N^+_D(R_1) \supseteq K_U^*$; if $k$ has an in-neighbor in $R_2^{**} \cup N^+_D(Q_2^{**}) \subseteq N^+_D[Q_2^{**}]$, then $k \in N^{++}_D[Q_2^{**}]$. $\blacksquare$

---

## 2. Theorem 2 — Strengthened Case-2 2-OKP + 1v Closures

Let $D = A_1 \sqcup A_2 \sqcup \{r\}$ be a finite loopless source-free 2-OKP + 1v digraph in Case 2 ($S_r := \mathrm{Src}(D - \{r\}) \neq \emptyset$, so $d^+_D(r) \ge |S_r| \ge 1$).

**Theorem 2 (Case-2 2-OKP + 1v Unconditional Closures).**
1. **(a) Two-QK Pairing Upgrade to Lane 106 Theorem 4.** Peel $H_0 := D - N^+_D[r]$ into isolated sources $I_{\mathrm{src}}$, non-isolated sources $K$ (deleting $V_K$ of size $\ge 2|K|$), and source-free 2-OKP remainder $H$ with Lane 104 Theorem 2 cover $(P_1, P_2)$ ($P_1 \cap P_2 = \emptyset$, $|P_1| + |P_2| \le |H|$). Then $D$ has a quasi-kernel of size $\le \lfloor n/2 \rfloor$ whenever:
   - $K \cap N^-_D(r) = \emptyset$ and **at least one** of $P_1, P_2$ is disjoint from $N^-_D(r)$: if both are disjoint, $\min(|\{r\}\cup K\cup P_1|, |\{r\}\cup K\cup P_2|) \le 1 + |K| + \lfloor |H|/2 \rfloor \le \lfloor n/2 \rfloor$; if $P_1 \cap N^-_D(r) = \emptyset$ and $P_2 \cap N^-_D(r) \neq \emptyset$, then $Q_{\mathrm{in}}^{(1)} := \{r\} \cup K \cup P_1$ and $Q_{\mathrm{out}}^{(2)} := K \cup P_2 \cup I_{\mathrm{src}}$ are both valid QKs of $D$ with
     ```math
     |Q_{\mathrm{in}}^{(1)}| + |Q_{\mathrm{out}}^{(2)}| = 1 + 2|K| + |P_1| + |P_2| + |I_{\mathrm{src}}| \le 1 + |V_K| + |H| + |I_{\mathrm{src}}| = n - d^+_D(r) \le n - 1,
     ```
     so $\min(|Q_{\mathrm{in}}^{(1)}|, |Q_{\mathrm{out}}^{(2)}|) \le \lfloor (n-1)/2 \rfloor \le \lfloor n/2 \rfloor$ regardless of $|I_{\mathrm{src}}|$!
   - OR, for the smaller $P \in \{P_1, P_2\}$ with $(K \cup P) \cap N^-_D(r) \neq \emptyset$, letting $I_{\mathrm{bad}} := I_{\mathrm{src}} \setminus N^{++}_D[K \cup P]$, we have $|I_{\mathrm{bad}}| \le d^+_D(r) + 1$: then $Q_{\mathrm{out}}^* := K \cup P \cup I_{\mathrm{bad}}$ is a valid QK of size $\le \lfloor n/2 \rfloor$. Moreover, **$I_{\mathrm{bad}}$ is always an independent set** with $N^-_D(I_{\mathrm{bad}}) \subseteq N^+_D(r)$ and $N^+_D(I_{\mathrm{bad}}) \cap (K \cup H) = \emptyset$.
2. **(b) Theorem 1' + $Q_2^{\dagger}$ Closure.** Applying Theorem 1' to $(A_1, A_2, \{r\})$ (or $(A_2, A_1, \{r\})$): if $|Q_1^*| \le \lfloor n/2 \rfloor$, we are done; if $r \in R_1 \cup R_2^{**} \cup N^+_D(Q_2^{**})$, $(Q_1^*, Q_2^{**})$ are two disjoint QKs of $D$; otherwise $Q_1^* = Q_1 \subseteq V \setminus \{r\}$ has $|Q_1| \ge \lfloor n/2 \rfloor + 1$ and $Q_2^{**} \subseteq V \setminus (Q_1 \cup \{r\})$ satisfies $|Q_2^{**}| \le n - 1 - |Q_1| \le \lfloor n/2 \rfloor - 1$ with $Q_2^{**} \cap N^-_D(r) = \emptyset$. Hence whenever $Q_2^{**} \cap N^+_D(r) = \emptyset$, $Q_2^{\dagger} := Q_2^{**} \cup \{r\}$ is a valid QK of $D$ of size $\le \lfloor n/2 \rfloor$.
3. **(c) One-Way $r$-Absorption.** If $r$ has no in-neighbors or no out-neighbors in $A_1$ (or in $A_2$), then $D[A_1 \cup \{r\}]$ (resp. $D[A_2 \cup \{r\}]$) is OKP, so $D$ is 2-OKP and admits a 2-disjoint-QK $N^+$-cover by Lane 104 Theorem 2.
4. **(d) $D - \{r\}$ Source-Peeling Closure.** Peel $H_0' := D - \{r\}$ into non-isolated sources $K_0$ (deleting $V_{K_0}$ of size $\ge 2|K_0|$), isolated sources $I_0$, and source-free 2-OKP remainder $H'$ with cover $(P'_1, P'_2)$, and set $I_r := \{x \in I_0 : N^-_D(x) \cap N^+_D[K_0] = \emptyset\} \subseteq S_r$. Then $K_0$ has no arcs to or from $H'$ in either direction, every $x \in I_0 \setminus I_r$ is 2-dominated by $K_0$, and $D$ has a QK of size $\le \lfloor (n-1)/2 \rfloor$ whenever $r \in N^+_D(K_0)$ (for arbitrary $I_r$), OR $I_r = \emptyset$ and $r \in N^{++}_D[K_0]$. $\blacksquare$

---

## 3. Sharp Boundary Witness `W15` ($n = 15$, Sink-Bearing & Sink-Free)

Even though **621,563 / 621,563** random, forced-T4-fail, and SA evaluations failed to break the combination `{Q1*, Q2**, Q2_dagger} (both orientations) + Theorem 4`, we constructed an explicit **15-vertex** Case-2 2-OKP + 1v digraph `W15` (in both sink-bearing and sink-free variants!) that **refutes** `{Q1*, Q2**, Q2_dagger} + Theorem 4`:

- **Vertices:** $r = 0$; $A_1 = \{1, 2, \dots, 14\}$ (acyclic), $A_2 = \emptyset$ (note: adding a disjoint $C_3$ yields an 18-vertex strictly 2-OKP + 1v witness with the same behavior).
- **Arcs (sink-bearing):** $0 \to 1, 2$; $1 \to 2, 3$; $2 \to 3, 4, \dots, 10$; $3 \to 0, 11, \dots, 14$.
- **Arcs (sink-free):** add $i \to 0$ for all $i \in \{4, \dots, 14\}$.
- **Failure of `{Q1*, Q2**, Q2_dagger} + Theorem 4` ($\lfloor 15/2 \rfloor = 7$):**
  - Both orientations of Theorem 1': $|Q_1^*| = 12 > 7$; $Q_2^{**} = \{2\}$ misses $1 \in S_r$; $Q_2^{\dagger} = \{0\}$ misses $\{11, 12, 13, 14\}$.
  - Theorem 4 ($H_0 = D - N^+_D[0]$): $K = \{3\}$ hits $N^-_D(0)$ ($Q_{\mathrm{in}}$ not independent), $|I_{\mathrm{src}}| = 7$, and $|Q_{\mathrm{out}}| = |\{3, 4, \dots, 10\}| = 8 > 7$.
- **Immediate Closure by Theorem 2(d) ($D - \{r\}$ Source-Peeling):** Peeling $D - \{0\}$ puts $1 \in K_0$, deletes $\{1, 2, 3\}$, leaves $I_r = \emptyset$, and yields $Q = \{1\}$ of size **$1 \le 7$** in both sink-bearing and sink-free modes!

---

## 4. Verification & Finite Search Summary

- **Exact Python Verification (`verify_all.py`, exit 0):**
  - Suite 1 (Theorem 1 Case-1 2-OKP + IS): **600 / 600** exact passes (`5-col: 225`, `2-acyc+IS: 225`, `2-OKP+1v: 150`).
  - Suite 2 (Theorem 1' All-Case-2 5-Colorable): `C_5 + 5 private sinks` (**30/30** disjoint-QK choices) + **250 / 250** random forced-All-Case-2 5-colorable digraphs (verifying the $V \setminus (K_U^* \cap S_I)$ invariant).
  - Suite 3 (Theorem 2 Case-2 2-OKP + 1v invariants): **225 / 225** exact passes (`46` Two-QK pairing hits, `19` $I_{\mathrm{bad}}$ independence/$N^-$ checks).
  - Suite 4 (`W15` sink-bearing & sink-free): exact refutation of `dag + t4` and closure by Theorem 2(d) ($|Q| = 1$).
- **Finite C++17 Search Evidence (not proofs):**
  - Case-1 2-OKP + IS (`probe_lift_and_case2.cpp`): **30,000 / 30,000** constructive passes (`0` failures).
  - Random 5-colorable Case-1 rate (`probe_lift_and_case2.cpp`): **19,519 / 20,000 (97.6%)** are Case-1 (closed unconditionally by Corollary 1A).
  - All-Case-2 5-colorable 30-choice Theorem 1' (`probe_case2_and_5col.cpp`, `sa_case2_and_5col.cpp`, `sa_attack_targets.cpp`, `sa_5col_30choice.cpp`): **153,582 / 153,582** passes (**0** failures for two disjoint QKs; minimum $\ge 11/30$ disjoint-QK choices across 61,160 adversarial SA evals).
  - Case-2 2-OKP + 1v (`probe_case2_and_5col.cpp`, `sa_case2_and_5col.cpp`, `sa_attack_targets.cpp`, `test_targeted_t4_fail.cpp`, `sa_break_dag_and_t4.cpp`): **621,563 / 621,563** random/forced-T4-fail/SA passes for `dag + t4` (with the hand-crafted `W15` witness cleanly separating `dag + t4` from Theorem 2(d)).

### Remaining Open Cores
1. **Full Unconditional Case-2 2-OKP + 1v Integral SQK:** Closing the residual regime where simultaneously $|I_{\mathrm{bad}}| \ge d^+_D(r) + 2$, $(K \cup P_i) \cap N^-_D(r) \neq \emptyset$, Theorem 1' + $Q_2^{\dagger}$ fails in both orientations, and Theorem 2(d) ($D - \{r\}$ peeling) leaves $I_r \neq \emptyset$ with $r \notin N^+_D(K_0)$.
2. **All-Case-2 5-Colorable Digraphs:** Proving unconditionally that at least one of the 30 $(I, A_1, A_2)$ choices of Theorem 1' (which empirically succeeded on $\ge 11/30$ choices in all 153,582 tests!) yields two disjoint QKs (or $|Q| \le \lfloor n/2 \rfloor$) when every $D - C_i$ has sources.
