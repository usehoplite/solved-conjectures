# KLS-Peeling 3-Part Refutation and Generalized $Q(W)$ Repair Analysis

## Summary

We settle both open questions left by Lane 29's KLS-Peeling program:

1. **Generalized $Q(W)$ Repair (Unconditional Validity, Half-Size Refuted):**
   For any digraph $D$ (even source-bearing), any maximal kernel-perfect (or maximal acyclic) $B$, any 1-kernel $R \in \mathcal{K}(D[B])$, any minimal $R_0 \subseteq R$ with $N^+_D(R_0) = Y := N^+_D(R)$, and any quasi-kernel $W \in \mathcal{Q}(D[U])$ where $U := V \setminus (R \cup Y)$, the repaired set

   ```math
   Q(W) := W \cup R_1 \cup S_{\mathrm{lost}}(W), \qquad
   R_1 := R_0 \setminus N^+_D(W), \qquad
   S_{\mathrm{lost}}(W) := (R \setminus R_0) \setminus N^{++}_D[W \cup R_1]
   ```

   is **unconditionally a valid quasi-kernel of $D$** (proved in Section 1; verified on 500 random digraphs / 533 $Q(W)$ pairs in `verify_all.py`). The stricter variant $Q_{\mathrm{strict}}(W) := W \cup R_1 \cup ((S'_2 \cup T_2) \setminus N^+_D(W))$ is also unconditionally valid, with $|Q(W)| \le |Q_{\mathrm{strict}}(W)|$.
   However, **repaired $Q(W)$ still fails the half-size bound $2|Q| \le |V|$** on single-$B$ obstructions—even when $B$ is the **unique** maximum-size acyclic subdigraph (unique minimum-FVS complement):
   - **Obstruction B1** ($n = 25$, oriented, fixed maximal acyclic $B$): $|K_1| = \min_W |Q(W)| = 13 > 12$, $\min_W |Q_{\mathrm{strict}}(W)| = 17$, $U_{\mathrm{safe}} = \emptyset$, $\mathrm{val}_{\mathrm{FSQK}}(\mathcal{F}_B) \ge 13/25 > 1/2$, while $\{y\} \subseteq Y$ is a valid QK of size $1$.
   - **Obstruction B2** ($n = 43$, 3 digons, **unique** max-size acyclic $B$, $\mathrm{fvs} = 3$): $|K_1| = \min_W |Q(W)| = 22 > 21$, $\mathrm{val}_{\mathrm{FSQK}}(\mathcal{F}_B) \ge 22/43 > 1/2$, true QK $\{y\}$ size $1$.
   - **Obstruction B3** ($n = 61$, 6 digons, **unique** max-size acyclic $B$, $\mathrm{fvs} = 3$): $|K_1| = \min_W |Q(W)| = 31 > 30$, $\mathrm{val}_{\mathrm{FSQK}}(\mathcal{F}_B) \ge 31/61 > 1/2$, true QK $\{y\}$ size $1$.

2. **3-Part KLS-Peeling Refuted (All Four Target Classes, Including Repaired $Q(W)$ and Fractional SQK):**
   Taking the minimum over all three maximized acyclic parts $B_0, B_1, B_2$ of a partition $V = V_0 \sqcup V_1 \sqcup V_2$ **fails both $|Q| \le \lfloor n/2 \rfloor$ and $\mathrm{val}_{\mathrm{FSQK}}(\mathcal{F}_{\text{3-part}}) \le 1/2$ simultaneously on all three parts** across every target class (using exact 3-fold symmetric cores with two disjoint $C_3$ components in each $U^{(i)}$ and asymmetric sink weights $(x_a, x_b, x_c)$ achieving $\alpha + 2\beta > 1$):

| Witness | Class | $n$ | $\lfloor n/2 \rfloor$ | Digons | $\chi(G)$ | Parts $(|K_1|, \min |Q(W)|)$ | $\mathrm{val}_{\mathrm{FSQK}}(\mathcal{F}_{\text{3-part}})$ LB | Explicit $Y$-based QK |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **W1** | $\vec{\chi} \le 3$, 6-col | 197 | 98 | 3 | $\le 6$ | $(99, 99)$ on all 3 | $99/197 > 1/2$ | 33 |
| **W2** | **4-col** ($\subseteq$ 5-col, 3-KP, $\vec{\chi} \le 3$) | 203 | 101 | 9 | $\le 4$ | $(102, 102)$ on all 3 | $102/203 > 1/2$ | 34 |
| **W3** | **Oriented** $\vec{\chi} \le 3$, 6-col | 343 | 171 | 0 | $\le 6$ | $(172, 174)$ on all 3 | $172/343 > 1/2$ | 54 |
| **W4** | **Oriented 5-col** ($\subseteq$ 3-KP, $\vec{\chi} \le 3$) | 379 | 189 | 0 | $\le 5$ | $(191, 190)$ on all 3 | $190/379 > 1/2$ | 62 |

   Notably, **W2 is 4-colorable** (hence 2-kernel-perfect, where KLS Theorem 10 succeeds on a 2-part partition), yet 3-part KLS-peeling on its 3-acyclic partition fails on all three parts. This also explains why Lane 29's SA on $n = 7..14$ saw 0 failures: the symmetric core + asymmetric sink weights needed to open $\alpha + 2\beta > 1$ push the failure threshold well above $n = 14$.

---

## 1. Unconditional Validity of the Generalized $Q(W)$ Construction

**Theorem 1.** *Let $D = (V, A)$ be any digraph, $B \subseteq V$ any induced subdigraph with a 1-kernel $R \in \mathcal{K}(D[B])$, $Y := N^+_D(R)$, $U := V \setminus (R \cup Y)$, and $R_0 \subseteq R$ any subset with $N^+_D(R_0) = Y$. For any quasi-kernel $W \in \mathcal{Q}(D[U])$, define $R_1 := R_0 \setminus N^+_D(W)$ and $S_{\mathrm{lost}}(W) := (R \setminus R_0) \setminus N^{++}_D[W \cup R_1]$. Then $Q(W) := W \cup R_1 \cup S_{\mathrm{lost}}(W)$ is a valid quasi-kernel of $D$.*

*Proof.*
1. **Independence:** $W$ is independent (as a QK of $D[U]$), and $R_1 \cup S_{\mathrm{lost}}(W) \subseteq R$ is independent (as a subset of the 1-kernel $R$). Since $N^+_D(R) = Y$ is disjoint from $U$, there are **zero arcs from $R$ to $U$**, hence zero arcs from $R_1 \cup S_{\mathrm{lost}}(W)$ to $W$. Conversely, no arc goes from $W$ to $R_1 = R_0 \setminus N^+_D(W)$ or to $S_{\mathrm{lost}}(W)$ (which is disjoint from $N^{++}_D[W \cup R_1] \supseteq N^+_D(W)$). Thus $Q(W)$ is independent.
2. **2-domination:**
   - $U \subseteq N^{++}_{D[U]}[W] \subseteq N^{++}_D[Q(W)]$ since $W \in \mathcal{Q}(D[U])$.
   - $R_0 = R_1 \cup (R_0 \cap N^+_D(W)) \subseteq N^+_D[Q(W)]$.
   - For every $y \in Y = N^+_D(R_0)$, choose $r \in R_0$ with $r \to y$. If $r \in R_1$, then $y \in N^+_D(R_1)$; if $r \in R_0 \setminus R_1 \subseteq N^+_D(W)$, then $w \to r \to y$ for some $w \in W$, so $y \in N^{++}_D(W)$. Hence $Y \subseteq N^{++}_D[Q(W)]$.
   - Every $x \in R \setminus R_0$ lies either in $N^{++}_D[W \cup R_1] \subseteq N^{++}_D[Q(W)]$ or in $S_{\mathrm{lost}}(W) \subseteq Q(W)$.
   Since $V = U \sqcup R_0 \sqcup Y \sqcup (R \setminus R_0)$, every vertex of $V$ is 2-dominated by $Q(W)$. $\square$

---

## 2. Exact Mechanism of the Half-Size Failure (Two-Sided Weight Squeeze)

Even though $Q(W)$ eliminates the validity failure of naive $K_2$, both $K_1 = R_0 \cup T_2$ and $Q(W)$ fail $2|Q| \le n$ simultaneously whenever:
1. Every $u \in U$ has a back-arc to $R_0$ (so $U_{\mathrm{safe}} = \emptyset$ and any nonempty $W$ kills $R_0$, dropping $S'_2$ to distance 3 unless $W$ directly 2-dominates $S'_2$ through $Y$), AND
2. $D[U]$ has **no 1-kernel** (e.g., $D[U] = C_3$), so every $W \in \mathcal{Q}(D[U])$ leaves a positive fraction $\beta$ of $T_2$ at distance 3 ($\beta = 1/3$ for uniform $C_3$).

In the single-$B$ obstructions ($D[U] = C_3$, $|S'_2| = s$, $|T_2| = 3t$, $c$ core vertices, $n = c + s + 3t$):
- $|K_1| = 1 + 3t > n/2 \iff s < 3t - (c - 2)$.
- $|Q(W)| = 1 + s + t > n/2 \iff s > t + (c - 2)$.

These hold simultaneously whenever $t \ge c - 1$ and $t + c - 2 < s < 3t - c + 2$:
- $c = 5$ (fixed $B$): $t = 4, s = 8 \implies n = 25$, $|K_1| = |Q(W)| = 13 > 12$.
- $c = 8$ (1 digon per $u_i$, unique min-FVS $\{u_0, u_1, u_2\}$): $t = 7, s = 14 \implies n = 43$, $|K_1| = |Q(W)| = 22 > 21$.
- $c = 11$ (2 digons per $u_i$, unique min-FVS $\{u_0, u_1, u_2\}$): $t = 10, s = 20 \implies n = 61$, $|K_1| = |Q(W)| = 31 > 30$.

---

## 3. Exact Construction & $\alpha + 2\beta > 1$ Threshold for 3-Part KLS-Peeling

In a 3-fold symmetric $\vec{\chi}(D) \le 3$ digraph with core parts $V_0, V_1, V_2$ and two disjoint $C_3$'s in each $U^{(i)} = \{a_j, b_j, c_j : j \neq i\}$ ($a_j \to b_j \to c_k \to a_j$ and $a_k \to b_k \to c_j \to a_k$):
- Each $y_i$ carries $s_i$ sinks (total $S = s_0 + s_1 + s_2$, landing in $S'_2(B_i)$ for all 3 parts).
- Each $(a_i, b_i, c_i)$ carries $(x_a, x_b, x_c)$ private sinks (total $M = 3(x_a + x_b + x_c)$, with $M/3$ in $S'_2(B_i)$ and $2M/3$ in $T_2(B_i)$).
- For uniform weights $x_a = x_b = x_c$, accidental cross-arcs $b_j \to c_i$ and $c_j \to a_i$ let $W = \{b_j, c_j\}$ 2-dominate $2/3$ of $S(a_i, b_i, c_i)$, giving $\alpha = 1/3$, $\beta = 1/3$, and $\alpha + 2\beta = 1$ (knife-edge cancellation).
- Breaking the sink symmetry to $(x_a, x_b, x_c) \approx (2k, 2k, k)$ (since $b_i$ has **zero** in-neighbors in $U^{(i)}$!) raises the worst-case loss over all 9 QKs of $U^{(i)}$ to

  ```math
  \min(x_a + x_b + 3x_c,\; 2x_a + x_b + x_c,\; 2x_b + 2x_c,\; 3x_a + x_b,\; x_a + 2x_b,\; 3x_b + x_c) = 6k > 5k = x_a + x_b + x_c,
  ```

  giving $\alpha + 2\beta = 6/5 > 1$ and opening a positive failure window for $S$ on all three parts simultaneously.

Variant cores yield **W1** (3 digons, $n = 197$), **W2** (split-root $r_i, r'_i$ with independent $\{r_0, r_1, r_2\}$, **4-colorable**, $n = 203$), **W3** (oriented $C_4$ root gadget + $w_i, q_i$ blockers, 0 digons, $n = 343$), and **W4** (oriented split-root, 0 digons, **5-colorable**, $n = 379$).

---

## 4. What Breaks the Obstruction & Strategic Takeaway

Every single-$B$ and 3-part KLS-peeling obstruction fails for the **exact same structural reason**: KLS-peeling restricts candidate QKs to $W \cup R'$ with $W \subseteq U, R' \subseteq R$, **forbidding any vertex from $Y = N^+_D(R_0)$**. Yet $Y$ is the bottleneck that 1-dominates both $S'_2$ and $U$ (and 2-dominates $T_2$ and $R_0^{\mathrm{bad}}$). Picking $Y$-vertices breaks every obstruction immediately ($\{y\}$ of size $1$ on B1/B2/B3; $\{y_0, y_1, y_2, a_0, a_1, a_2\} \cup S(c_0, c_1, c_2)$ of size $33 \le 98$ on W1, $34 \le 101$ on W2, $54 \le 171$ on W3, $62 \le 189$ on W4).

Therefore, any general SQK proof extending KLS-peeling beyond zero-back-arc digraphs (Lane 29 Theorem B1) **must** include a **$Y$-peeling** candidate (or allow swapping $Y$-vertices into the QK) rather than restricting to $U \cup R$ across one or three parts.

---

## 5. Verification & Scope Limits

- All claims are verified with exact integer and `Fraction` arithmetic by running `python3 scratch/sqk-lane-kls-3part-repair/verify_all.py`.
- No Lean files or repository files outside `scratch/sqk-lane-kls-3part-repair/` were modified.
- Lane 29's original `scratch/sqk-lane-kls-general/REPORT.md` was not present in this checkout; its exact definitions and obstruction parameters were confirmed from swarm context entries `sc_4ac22ccca6770f8d04401b86b7a3cb629a912402bb52aad4948ec133656db0df`, `sc_95edbfb5227d00ae582b7745b0bcf39a2f836d094758d51bb4fd73f918a6bb55`, and thread `thr_5217fb80f0bd48d8a035db5616014387`.
