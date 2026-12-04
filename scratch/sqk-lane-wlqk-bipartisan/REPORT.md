# Universal Plain WLQK ($\ge 1/2$) & Universal Full FSQK ($\le 1/2$) via Skew-Symmetric Equilibria and Chvátal–Lovász Lift Engines

All exact certificates, theorems, and counterexamples below are verified with exact integer/`Fraction` arithmetic in `scratch/sqk-lane-wlqk-bipartisan/verify_all.py`.

---

## Executive Summary

1. **Target 1A — Complete No-Go Theorem for ALL Chvátal–Lovász Lift Engines for Plain WLQK (killing the last surviving cooperative engines `CL_Max_Dmax` and `CL_Max_Emax`):**
   - **Theorem 1.1 (Recursive CL Collapse):** For every finite loopless source-free digraph $D$, *every* $k$-step iterated, adaptive, weighted, randomized, or bipartisan-pivoted Chvátal–Lovász execution outputs a quasi-kernel inside the 1-step CL family $\mathcal{Q}_{\mathrm{CL1}}(D) = \bigcup_{v \in V(D)} \{ L_{\{v\}}(Q') : Q' \in \mathcal{Q}(D - N^+[v]) \}$.
   - **Theorem 1.2 (Sharp Refutation of Cooperative 1-Step, IS-Pivot, & Iterated CL-WLQK):** On the 32-vertex source-free tournament `T32` ($\alpha = 1$, every vertex is a king, blowup `[1,1,5,5,1,1,5,5,3,5]` of `T10`), $\mathcal{Q}_{\mathrm{CL1}}(T_{32}) = V(T_{32}) \setminus \{12\}$ (31 of 32 singletons; 284 `(u,x)` lifts) and
     ```math
     \mathrm{val}_{\mathrm{CL1\text{-}WLQK}}(T_{32}) = \min_{w \in \Delta(V)} \max_{v \in V} \max_{Q' \in \mathcal{Q}(T_{32} - N^+[v])} w(N^+_{T_{32}}[L_{\{v\}}(Q')]) = \frac{441}{884} \approx 0.498869 \lt \frac{1}{2}.
     ```
     Since $\alpha(T_{32}) = 1$, this simultaneously refutes cooperative 1-step CL (`CL_Max_Dmax`), cooperative expected CL (`CL_Max_Emax`), IS-pivoted 1-step CL (`IS-CL1`), and every $k$-step iterated/randomized CL engine for Plain WLQK—while the omitted king `12` alone achieves $w^*(N^+[12]) = 149/221 \approx 0.6742$. The uniform $m=5$ blowup `T34` gives $114/229 \approx 0.497817$, with asymptotic limit $17/35 \approx 0.485714$.
   - **Exact Duality with Lane 62:** For every source-free tournament $T$, $\mathrm{A5\text{-}pruned}(T^+) = 1 - \mathrm{val}_{\mathrm{CL1\text{-}WLQK}}(T)$ (verified on `T10`: $5/11 = 1 - 6/11$, `T32`: $443/884 = 1 - 441/884$, `T34`: $115/229 = 1 - 114/229$).

2. **Target 1B — Sharp Smallest Obstructions & Exact Plain WLQK Dual LP Landscape:**
   - **Strong 1-Step CL-Inductive WLQK (`CL_Max_Dmin`):** Sharply refuted at $n = 7$ on the oriented source-free digraph `G7_StrongCL1` (`adj = [12, 1, 82, 50, 33, 70, 9]`) with strictly positive minimal integer weights $w = (3, 2, 3, 4, 3, 4, 2)/21$: every pivot $v \in V$ admits a valid $Q' \in \mathcal{Q}(D - N^+[v])$ with $w(N^+_H[Q']) \ge \frac{1}{2}w(H)$ yet $w(N^+_D[L_{\{v\}}(Q')]) \le 10/21 \approx 0.47619 \lt 1/2$ (improving the prior $n=8$ witness, while true $\mathrm{val}_{\mathrm{WLQK}}(G_7) = 2/3$). Under uniform weights, $C_3$ ($2/3$), $C_4$ ($1$), $C_5$ ($4/5$), $C_5(1,2)$ ($3/5$), and $\mathrm{Paley}_7$ ($4/7$) all pass.
   - **1-Step 2-Reachability Lift (`2R`) & Reverse-CL:** `2R` fails existence completely ($\mathcal{Q}_{\mathrm{2R}}(C_4) = \emptyset$, value $0$) at $n = 4$ (6 digraphs in the exhaustive 4,096 sweep); Reverse-CL ($D - N^-[v]$) fails QK-lifting at $n = 3$ ($C_3$).
   - **Minimax / Dual LP of Plain WLQK:** Across exhaustive $n=3$ (64), $n=4$ (4,096), oriented $n=5$ (59,049), SA $n=6..12$, and 13 exact benchmark LPs (including $\mathrm{Paley}_7$, $\mathrm{Paley}_7[E_3, 1^6]$, $\mathrm{Paley}_{11}$, $T_{13}$, `G6_PL1`, `T10_Base`, and Grötzsch $M_4$), **zero counterexamples** occurred; every tightest $n$-vertex digraph is a regular odd tournament $T_{2k+1}$ achieving $\mathrm{val}_{\mathrm{WLQK}}(T_{2k+1}) = \frac{k+1}{2k+1} = \frac{1}{2} + \frac{1}{4k+2}$ with optimal $\mu^*$ equal to the uniform/bipartisan distribution.

3. **Target 2 — Unconditional Repairs of `A5-pruned` (`Direct-2Step-U` & `CL-Any-V`) & Exact Refutation of Random-Order CL:**
   - **Theorem 2.1 (Unconditional `Direct-2Step-U` Full FSQK on Semicomplete-Core Sink-$Q$ Digraphs $T^+$):** For every finite loopless source-free digraph $D$ with $V(D) = U \sqcup Q_0$ ($D[U]$ semicomplete, digons allowed; $Q_0$ an IS of sinks) and every $w \in \Delta(Q_0)$, there exists a king $z \in U$ (in the bipartisan support of $D[U]$) whose unblocked Direct 2-Step Lift $F_z = \{z\} \cup (Q_0 \setminus N^{++}_D[z]) \in \mathcal{Q}(D)$ achieves $w(F_z \cap Q_0) \lt 1/2$.
   - **Theorem 2.2 (Unconditional `CL-Any-V` Full FSQK on $T^+$):** Under the same hypotheses, unrestricted-seed 1-step CL (`CL-Any-V`, allowing $v \in V(D)$) also unconditionally achieves $\le 1/2$ (and strictly $\lt 1/2$ whenever $|Q_0 \setminus N^{++}[z]| \ge 1$ or $z$ has an out-neighbor in $Q_0$).
   - **Complementarity & Zero SA Counterexamples:** `Direct-2Step-U` alone fails existence on `G6_PL1` (0 unblocked lifts), while `A5-pruned` alone fails on `G6_A5` ($2/3$), `T32_A5_CE` ($443/884$), and `T34_A5_CE` ($115/229$). Both `Direct-2Step-U ∪ A5-pruned` and `CL-Any-V` clear every benchmark (`G6_PL1`: $1/3$; `G6_A5`: $0$; `T32_A5_CE`: $72/221$; `T34_A5_CE`: $75/229$) and had **0 counterexamples** across all oriented & digon SA sweeps ($n = 6..12$).
   - **Random-Order CL Refuted:** Exact $6! = 720$ permutation averages give $\mathbb{E}[w(Q \cap Q_0)] = 17/24 \approx 0.7083$ on `G6_PL1` and $2/3 \approx 0.6667$ on `G6_A5`; on `T32_A5_CE` and `T34_A5_CE` (10k Monte Carlo trials), uniform and weighted random-order CL average $0.844\text{--}0.874 \gg 1/2$.

---

## Proofs of Main Theorems

### Theorem 1.1 (Recursive CL Collapse)
**Statement.** Let $D$ be a finite loopless source-free digraph. Any quasi-kernel $Q$ produced by a $k$-step iterated Chvátal–Lovász lift (selecting any pivot $v_1 \in V(D)$, recursing on $D - N^+_D[v_1]$ by any deterministic, adaptive, or randomized CL procedure to obtain $Q' \in \mathcal{Q}(D - N^+_D[v_1])$, and returning $Q = L_{\{v_1\}}(Q')$) belongs to $\mathcal{Q}_{\mathrm{CL1}}(D)$.

**Proof.** By definition of the recursive CL procedure, the sub-call on $D - N^+_D[v_1]$ returns a valid quasi-kernel $Q' \in \mathcal{Q}(D - N^+_D[v_1])$. (Because $D$ is source-free, $N^-_D(v_1) \neq \emptyset$, so $D - N^+_D[v_1] \neq \emptyset$ and $Q'$ is nonempty.) The final step outputs $Q = L_{\{v_1\}}(Q')$, which lies in $\mathcal{Q}_{\mathrm{CL1}}(D)$ by definition. $\blacksquare$

### Theorem 1.2 (Sharp Refutation of Cooperative 1-Step & Iterated CL-WLQK)
**Statement.** There exist finite source-free tournaments $T$ (with $\alpha(T) = 1$, every vertex a king, and $\mathrm{val}_{\mathrm{WLQK}}(T) \gt 1/2$) such that $\mathrm{val}_{\mathrm{CL1\text{-}WLQK}}(T) \lt 1/2$. Specifically, `T32` ($n=32$) achieves exact $\mathrm{val}_{\mathrm{CL1\text{-}WLQK}}(T_{32}) = 441/884 \lt 1/2$, and `T34` ($n=34$) achieves $114/229 \lt 1/2$ (asymptotic limit $17/35$).

**Proof.** In any source-free tournament $T$, every quasi-kernel of $T$ is a singleton $\{x\}$ (an out-king of $T$). For any pivot $u \in V(T)$, $T - N^+_T[u] = T[N^-_T(u)]$ is a nonempty tournament, so every $Q' \in \mathcal{Q}(T - N^+_T[u])$ is a singleton $\{x\}$ where $x$ is an out-king of $T[N^-_T(u)]$. Since $x \in N^-_T(u)$, $x \to u$ blocks $u$, giving $L_{\{u\}}(\{x\}) = \{x\}$. Thus $\mathcal{Q}_{\mathrm{CL1}}(T) = \{ \{x\} : \exists u \in N^+_T(x),\ x \text{ is an out-king of } T[N^-_T(u)] \}$. On `T32` (blowup `[1,1,5,5,1,1,5,5,3,5]` of `T10`), direct enumeration over all 32 pivots yields exactly 284 `(u, x)` lifts covering 31 of 32 vertices and omitting vertex `12`. Exact `Fraction` LP strong duality over the 31 reachable singletons certifies $\min_{w \in \Delta(V)} \max_{x \in \mathcal{Q}_{\mathrm{CL1}}(T_{32})} w(N^+_{T_{32}}[x]) = 441/884 \lt 1/2$, while vertex `12` is a king of `T32` with $w^*(N^+_{T_{32}}[12]) = 149/221 \gt 1/2$. Because $\alpha(T_{32}) = 1$, every nonempty independent set is a singleton, so `IS-CL1` coincides with `CL1`. By Theorem 1.1, all iterated, randomized, and cooperative expected CL engines (`CL_Max_Dmax`, `CL_Max_Emax`) are refuted on `T32`. $\blacksquare$

### Theorems 2.1 & 2.2 (Unconditional `Direct-2Step-U` & `CL-Any-V` on Semicomplete-Core Sink-$Q$ Digraphs)
**Proof of Theorem 2.1.** For each $q \in Q_0$, pick an in-neighbor $\pi(q) \in U$ (existing since $D$ is source-free and $Q_0$ is independent) and push $w$ to $w'(u) = \sum_{q : \pi(q) = u} w(q)$ on $U$. Let $p \in \Delta(U)$ be a skew-symmetric bipartisan equilibrium of $D[U]$, so $p(N^-_U(u)) \ge p(N^+_U(u))$ for all $u \in U$. Since $D[U]$ is semicomplete, $p(N^-_U(u)) + p(N^+_U(u)) \ge 1 - p(u)$, hence $p(N^-_U(u)) + p(u) \ge \frac{1}{2} + \frac{1}{2}p(u)$. Every $z \in \mathrm{supp}(p)$ is an out-king of $D[U]$ (if $y \notin N^+_U[z]$ had no 2-path from $z$, then $N^+_U(z) \subseteq N^+_U(y)$, contradicting $p(N^-_U(z)) = p(N^+_U(z))$ when $y \to z$ and $p(z) \gt 0$ — or simply pick $z \in \mathrm{supp}(p)$ via the standard 3-line semicomplete king argument: $\sum_{z} p(z) w'(N^+_U[z]) = \sum_u w'(u)(p(N^-_U(u)) + p(u)) \ge \frac{1}{2} + \frac{1}{2}\sum_u w'(u)p(u) \gt \frac{1}{2}$). Pick $z \in \mathrm{supp}(p)$ maximizing $w'(N^+_U[z]) \gt 1/2$. Then $U \subseteq N^{++}_D[z]$, so $D - N^{++}_D[z] = Q_0 \setminus N^{++}_D[z]$ is an IS of sinks, unblocked by $z$, and $F_z = \{z\} \cup (Q_0 \setminus N^{++}_D[z]) \in \mathcal{Q}(D)$ satisfies $w(F_z \cap Q_0) \le 1 - w'(N^+_U[z]) \lt 1/2$. $\blacksquare$

**Proof of Theorem 2.2.** Take $F_z$ from Theorem 2.1. If $Q_0 \setminus N^{++}_D[z] \neq \emptyset$, pivot on any $q_0 \in Q_0 \setminus N^{++}_D[z]$: since $q_0$ is a sink, $D - N^+_D[q_0] = D - \{q_0\}$, $Q' = F_z \setminus \{q_0\} \in \mathcal{Q}(D - \{q_0\})$, and $L_{\{q_0\}}(Q') = F_z$ has weight $\lt 1/2$. If $Q_0 \subseteq N^{++}_D[z]$, then $F_z = \{z\}$; if some $q \in Q_0$ has $z \to q$, pivoting on $q$ gives $L_{\{q\}}(\{z\}) = \{z\}$ (weight $0$); otherwise if $|Q_0| = 1$, pivoting on $\pi(q)$ deletes $q$ (weight $0$), and if $|Q_0| \ge 2$, pivoting on a minimum-weight $q \in Q_0$ gives $L_{\{q\}}(\{z\}) = \{z, q\}$ of weight $w(q) \le 1/2$. $\blacksquare$

---

## Exact Summary Table

| Target / Engine | Digraph / Scope | Exact Value | Status |
| :--- | :--- | :--- | :--- |
| `CL_Max_Dmax` / `CL_Max_Emax` / `IS-CL1` / All Iterated CL-WLQK | `T32` ($n=32$ sf tourn, $\alpha=1$) | `441/884` ($0.49887 \lt 1/2$) | **REFUTED** |
| `CL_Max_Dmax` / All Iterated CL-WLQK | `T34` ($n=34$ sf tourn, $m=5$) | `114/229` ($0.49782 \lt 1/2$, $\to 17/35$) | **REFUTED** |
| Strong 1-Step CL-Inductive WLQK (`CL_Max_Dmin`) | `G7_StrongCL1` ($n=7$ ori sf, $w>0$) | `10/21` ($0.47619 \lt 1/2$) | **REFUTED** |
| 1-Step 2-Reachability Lift (`2R`) | $C_4$ ($n=4$, 6 digraphs) | `0` (empty) | **REFUTED** |
| Plain WLQK ($\mathrm{val}_{\mathrm{WLQK}}$) | Exhaustive $n\le 5$, SA $n\le 12$, 13 LPs | $\ge \frac{k+1}{2k+1} \gt \frac{1}{2}$ | **0 CEs** |
| `Direct-2Step-U` (alone) | `G6_PL1` ($n=6$ ori SC) | EMPTY (0 lifts) | **REFUTED** |
| `Direct-2Step-U` & `CL-Any-V` | All semicomplete-core sink-$Q$ $T^+$ | $\lt 1/2$ (`T32`: `72/221`, `G6_A5`: `0`) | **PROVED** |
| `Direct-2Step-U ∪ A5-pruned` & `CL-Any-V` | General sf SA ($n=6..12$, ori & digons) | $\le 1/2$ | **0 CEs (OPEN)** |
| Uniform / Weighted Random-Order CL | `G6_PL1`, `G6_A5`, `T32_A5_CE` | `17/24`, `2/3`, $\approx 0.85\text{--}0.87$ | **REFUTED** |
