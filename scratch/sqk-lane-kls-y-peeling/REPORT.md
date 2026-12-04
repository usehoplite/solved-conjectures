# KLS + $Y$-Peeling ($\{K_1, Q(W), Q_Y\}$) & the $\alpha(D) > n/2$ Dichotomy

All scripts and exact verifiers live in `scratch/sqk-lane-kls-y-peeling/`. No Lean files or repository files outside `scratch/sqk-lane-kls-y-peeling/` were modified.

## 1. Executive Summary

We tested Lane 31's symmetry-breaking diagnosis (**3-Candidate KLS + $Y$-Peeling** $\{K_1, Q(W), Q_Y\}$) and the **$\alpha(D) > n/2$ / Max-$|Y|$** reductions against both Full SQK ($2|Q| \le |V|$) and FSQK ($\mathrm{val}_{\mathrm{FSQK}} \le 1/2$). Every result below is verified with exact integer and `fractions.Fraction` arithmetic in `scratch/sqk-lane-kls-y-peeling/verify_all.py`.

| Target / Family | Verdict | Witness / Scope | Exact Bounds & Fractional Value | True Small QK |
|---|---|---|---|---|
| **(Y1-H)** 1-nbr Reverse-Lift ($H = V \setminus N^+[Q_Y^0]$) | **Valid, Refuted** | **B1** ($n = 25$, oriented 0-digon) | $K_1 = Q(W) = Y\_H = YU\_H = 13 > 12$; $\mathrm{val} \ge 13/25 > 1/2$ | $\{y\}$ (size $1$) |
| **(Y2-Z)** Zero-back-arc $Y$-seeded $Z$-lift | **Refuted** | **`Y4+C3`** ($n = 71$, oriented 0-digon, 0 back-arcs $R \setminus R_0 \to Y$) | $K_1 = 43$, $Q(W) = Y\_Z\_\mathrm{safe} = Y\_Z\_\mathrm{rep} = 36 > 35$; $\mathrm{val} \ge 36/71 > 1/2$ | $YU\_Z\_\mathrm{safe} = 9$ |
| **All 8 KLS+$Y$/$(Y \cup U)$ Candidates (Single $B$)** | **Refuted** | **YK1** ($n = 43$, oriented 0-digon, $\vec{\chi} \le 3$, 5-col, $|R| = 35 > 21.5$) | $K_1 = Q(W) = Q_{\mathrm{pruned}}(W) = 22 > 21$, $Y\_H = YU\_H = 33$, all 4 $Z$-lifts EMPTY; $\mathrm{val} \ge 22/43 > 1/2$ | $\{y_1, u_{A,2}\} \cup T_{A,1}$ (size $8$) |
| **All 8 Candidates with Source-Free $D[Y]$ & $D[Y \cup U]$** | **Refuted** | **YK2** ($n = 59$, oriented 0-digon, $|R| = 49 > 29.5$) | $K_1 = 31$, $Q(W) = Q_{\mathrm{pruned}}(W) = 30 > 29$, $Y\_H = YU\_H = 47$, all 4 $Z$-lifts EMPTY; $\mathrm{val} \ge 30/59 > 1/2$ | $\{y_3, u_{A,2}\} \cup T_{A,1}$ (size $11$) |
| **All 8 Candidates on UNIQUE Max-Size Acyclic $B$** | **Refuted** | **YK3** ($n = 115$, unique min-FVS $= 6$, unique min-$|U| = 6$) | $K_1 = Q(W) = Q_{\mathrm{pruned}}(W) = 58 > 57$, $Y\_H = YU\_H = 93$, all 4 $Z$-lifts EMPTY; $\mathrm{val} \ge 58/115 > 1/2$ | $\{y_1, u_{A,2}\} \cup T_{A,1}$ (size $20$) |
| **3-Part $\vec{\chi}(D) \le 3$ $\{K_1, Q(W), Y\_Z\_\mathrm{safe}, Y\_Z\_\mathrm{rep}\}$** | **Refuted** | **YK4** ($n = 498$, 3-fold symmetric, all 3 maximized $B_0, B_1, B_2$) | All 3 parts: $K_1 = 304 > 249$, $\min Q(W) \ge 251 > 249$, $Y\_Z\_\mathrm{safe} = Y\_Z\_\mathrm{rep} =$ EMPTY; $\mathrm{val} \ge 251/498 > 1/2$ | Explicit QK size $64$ |
| **Max-$|Y|$ KLS Selection ($K_1$ / $\{K_1, Q(W)\}$)** | **Refuted** | **MY1** ($n = 67$, 0-digon) & **MY2** ($n = 307$, 0-digon) | MY1: $|Y| = 21 > 20$, $K_1 = 37 > 33$; MY2: $|Y| = 47 > 46$, $K_1 = 155, Q(W) = 165 > 153$; $\mathrm{val} \ge 155/307 > 1/2$ | Small $Y$-based QKs |
| **Pure-Sink $\alpha(D) > n/2$ Bridge** | **Proved** | Any sf $D$ with independent sink set $R$, $|R| > n/2$, $N^+(R) = \emptyset$ | Reduces Full SQK to Simultaneous FSQK+WLQK on $D[V \setminus R]$; unconditional SQK if $D[V \setminus R]$ has a 1-kernel / is 2-KP / 4-col / Semicomplete+Sinks | Direct $Q_0 \cup (R \setminus N^{++}[Q_0])$ |

## 2. Analysis of $Y$-Peeling Candidates (Task 1)

Given a maximal acyclic (or maximal kernel-perfect) $B \subseteq V$, $R \in \mathcal{K}(D[B])$, $Y = N^+_D(R)$, $U = V \setminus (R \cup Y)$, minimal $R_0 \subseteq R$ with $N^+_D(R_0) = Y$, and $R \setminus R_0 = S'_2 \sqcup T_2$, we evaluate all natural $Y$-seeded and $(Y \cup U)$-seeded candidates:

1. **(Y1-H) 1-Neighborhood Reverse-Lifting:** For $Q_0 \in \mathcal{Q}(D[Y])$ (or $\mathcal{Q}(D[Y \cup U])$), set $H = V \setminus N^+_D[Q_0]$, take $Q_H \in \mathcal{Q}(D[H])$, and output $Q_Y = Q_H \cup (Q_0 \setminus N^+_D(Q_H))$.
   - **Unconditionally valid** (standard Reverse-Lifting; verified on 346 lifts across 150 random source-free digraphs).
   - **Refuted immediately on B1 ($n = 25$):** On B1, $Q_0 = \{y\}$ gives $H = R_0 \cup T_2$, an independent set of size $13 > 12$. Hence $Q_H = H$ kills $y$ and collapses $Q_Y$ back to $K_1$ of size $13 > 12$ (`Y_H = YU_H = 13`). Deleting only $N^+_D[Q_0]$ discards distance-2 coverage of $R$.

2. **(Y2-Z) Distance-2 Residual $Y$-Peeling:** For $Q_0 \in \mathcal{Q}(D[Y])$ (or $\mathcal{Q}(D[Y \cup U])$), set $Z = V \setminus N^{++}_D[Q_0]$:
   - **`Z_safe`:** $Q_0 \cup Q_Z$ for $Q_Z \in \mathcal{Q}(D[Z])$ with $N^+_D(Q_Z) \cap Q_0 = \emptyset$ (valid whenever such $Q_Z$ exists).
   - **`Z_rep`:** $Q_Z \cup (Q_0 \setminus N^+_D(Q_Z))$ whenever it is a valid QK of $D$.
   - On B1 ($n = 25$), $Z = \emptyset$, so both yield $\{y\}$ of size $1$.
   - **Zero-back-arc refutation (`Y4+C3`, $n = 71$, oriented 0-digon):** With $Y = \{y_0, y_1, y_2, y_3\}$ (a 4-vertex tournament with acyclic $\{y_3, y_0, y_1\} \subseteq B$), $U = C_3$, reversed-cyclic arcs $Y \to U$ ($y_0 \to u_0, y_1 \to u_2, y_2, y_3 \to u_1$), and zero back-arcs from $S'_2 \cup T_2$ to $Y$, every $Q_Y^0 \in \mathcal{Q}(D[Y])$ puts two vertices of $U$ at exact distance $2$ (removing them from $Z$ and isolating their $28$ sinks in $Z$) plus $7$ sinks of $S'_2$ in $Z$, giving `K1 = 43`, `QW = Y_Z_safe = Y_Z_rep = 36 > 35` ($\mathrm{val} \ge 36/71 > 1/2$). Here `YU_Z_safe = 9` survives only by picking an independent pair $\{y_i, u_j\} \in \mathcal{Q}(D[Y \cup U])$.

## 3. Complete Refutation of All 8 KLS + $Y$-Peeling Candidates (Task 2)

### The Back-Arc + Distance-2 Trap Mechanism
Every $t \in T_2$ has in-degree $0$ inside $D[B]$, so adding back-arcs $T_2 \to Y$ preserves acyclicity of $B$ and independence of $R$. In **YK1 ($n = 43$, oriented 0-digon)**:
- Core: $R_0 = \{r\}$, $Y = \{y_0, y_1\}$ with $r \to y_0, y_1$ and $y_0 \to y_1$; two disjoint $C_3$'s $U_A, U_B \subseteq U$ with $y_0 \to U_A \to r$ and $y_1 \to U_B \to r$.
- Sinks/back-arcs: $y_1 \to S'_2$ ($13$ sinks), $U_A \to T_A$ ($3 \times 6 = 18$ sinks), $U_B \to T_B$ ($3 \times 1 = 3$ vertices) with **back-arcs $T_B \to y_0$** (not $y_1$, keeping $R_0 = \{r\}$ unique!).
- **Why ALL 8 candidates fail simultaneously:**
  - $K_1 = \{r\} \cup T_A \cup T_B$ has size $1 + 18 + 3 = 22 > 21$.
  - Every $W \in \mathcal{Q}(D[U])$ picks one vertex from $U_A$ and one from $U_B$, killing $r$ ($R_1 = \emptyset$); because $T_B \to y_0 \to y_1 \to S'_2$ has length $3$, neither $W$ nor $T_{B,\mathrm{miss}}$ 2-dominates $S'_2$, so even **pruned** $Q_{\mathrm{pruned}}(W)$ has size $2 + 13 + 6 + 1 = 22 > 21$.
  - Every $Q_0 \in \mathcal{Q}(D[Y])$ AND every $Q_0 \in \mathcal{Q}(D[Y \cup U])$ **must contain $y_0$** (which is a source in $D[Y \cup U]$):
    - In `Y_H` / `YU_H`, $N^+[y_0]$ removes $y_1$ and $U_A$, leaving all $13 + 18 = 31$ sinks of $S'_2 \cup T_A$ isolated in $H$, so `Y_H = YU_H = 33 > 21`.
    - In `Y_Z_safe` / `Y_Z_rep` / `YU_Z_safe` / `YU_Z_rep`, $Z$ always contains at least one vertex $t \in T_B$ with a back-arc $t \to y_0$: `Z_safe` violates independence, and `Z_rep` deletes $y_0$, dropping $T_A$ (at distance $2$ from $y_0$ via $U_A$, with zero arcs $R \to U$) to **distance $3$**, so all 4 $Z$-lift families are **empty**!
  - Exact fractional lower bound: $\mathrm{val}_{\mathrm{FSQK}}(\mathcal{F}_{\text{KLS}+Y}) \ge 22/43 > 1/2$.
  - **What beats it:** $Q^* = \{y_1, u_{A,2}\} \cup T_{A,1}$ (size **8**), which **skips the source $y_0$ of $D[Y \cup U]$** because $u_{A,2} \to r \to y_0$ 2-dominates $y_0$ **through $R_0$**!

### Strengthened Witnesses (YK2, YK3, YK4)
- **YK2 ($n = 59$, oriented 0-digon, source-free $D[Y]$ & $D[Y \cup U]$):** Replaces $y_0$ by a directed $C_3$ $\{y_0, y_1, y_2\}$ with $\{y_0, y_1, y_2\} \to y_3, U_A$, $y_3 \to U_B, S'_2$ ($18$ sinks), $T_A$ ($27$ sinks), $T_B \to \{y_0, y_1, y_2\}$. Both $D[Y]$ and $D[Y \cup U]$ are **source-free**, yet all 8 candidates fail (`K1 = 31`, `QW = Qpruned = 30 > 29`, `Y_H = YU_H = 47`, all 4 `Z_* = EMPTY`, $\mathrm{val} \ge 30/59 > 1/2$; true QK size $11$).
- **YK3 ($n = 115$, UNIQUE max-size acyclic $B$):** Attaches $2$ private digon-lock vertices in $Y \cap B$ to each $u \in U_A \cup U_B$ (6 vertex-disjoint $K_{1,2}$ digon stars), forcing $U_A \cup U_B$ as the **unique** min-FVS of size $6$ and $B = V \setminus (U_A \cup U_B)$ as the **unique** max-size acyclic subdigraph (and unique min-$|U|$). All 8 candidates fail (`K1 = QW = Qpruned = 58 > 57`, `Y_H = YU_H = 93`, all 4 `Z_* = EMPTY`, $\mathrm{val} \ge 58/115 > 1/2$; true QK size $20$).
- **YK4 ($n = 498$, 3-part $\vec{\chi}(D) \le 3$):** 3-fold symmetric construction with explicit 3-acyclic partition $V_0 \sqcup V_1 \sqcup V_2$ and 3 maximized acyclic parts $B_i = V_i \cup S_{\mathrm{sinks}}$ ($9 \times 50 = 450$ sinks + 48 core vertices). On **all 3 parts simultaneously**: `K1 = 304 > 249`, `min QW >= 251 > 249` (verified exhaustively over all $2^{10}$ subsets of `dom_A`), `Y_Z_safe = Y_Z_rep = EMPTY` ($\mathrm{val} \ge 251/498 > 1/2$), while an explicit Chvátal–Lovász QK on $H_0$ has size **64** $\ll 249$.

## 4. One-Step Inductive Reductions & $\alpha(D) > n/2$ Dichotomy (Task 3)

1. **Theorem (Pure-Sink $\alpha(D) > n/2$ Bridge — Proved):** Let $D$ be source-free with an independent set $R$ of sinks ($N^+_D(R) = \emptyset$) of size $|R| > n/2$, and $S = V \setminus R$ ($|S| < n/2$). Then $D[S]$ is source-free, and for every $Q_0 \in \mathcal{Q}(D[S])$, $Q := Q_0 \cup (R \setminus N^{++}_D[Q_0])$ is unconditionally a valid QK of $D$ with $|Q| = |Q_0| + |R| - |R \cap N^{++}_D[Q_0]|$. Choosing one in-neighbor $\phi(r) \in S$ per $r \in R$ with $w(s) = |\phi^{-1}(s)|$, $2|Q| \le n$ reduces directly to Simultaneous FSQK + WLQK on $D[S]$; in particular, Full SQK holds unconditionally whenever $D[S]$ has a 1-kernel (giving $|Q_0| \le |S| < n/2$), or is 2-KP / 4-colorable / Semicomplete+Sinks. (Verified on 250 random digraphs / 1,111 $Q_0$-lifts.)
2. **Refutation of General $\alpha(D) > n/2$ $S$-Seeded Lifts (with Back-Arcs $R \to S$):** Both **YK1** ($|R| = 35/43$) and **YK2** ($|R| = 49/59$, source-free $D[S]$) refute all four natural $S$-seeded QK constructions (`S_pure`, `S_Z_safe`, `S_Z_rep`, `S_H`) with $\mathrm{val}_{\mathrm{FSQK}} > 1/2$. Any proof for $\alpha(D) > n/2$ must allow $Q \cap S$ to **omit** vertices of $S$ that are 2-dominated via $S \to R \to S$.
3. **Refutation of Max-$|Y|$ KLS Selection:**
   - **MY1 ($n = 67$, oriented 0-digon):** $R_0 = \{r\}$, $Y = T_{21}$ (cyclic regular tournament), $U = T_9$, $d = 4$ sinks per $u \in U$. Since $Y$ and $U$ are tournaments, every independent set $R'$ avoiding $r$ satisfies $|N^+_D(R')| \le 20 < 21 = |N^+_D(r)|$. Thus **every** independent set (and every maximal acyclic $B$) maximizing $|Y|$ contains $r$, yet $|K_1| = 37 > 33$.
   - **MY2 ($n = 307$, oriented 0-digon):** $Y = T_{47}$ with $2$ sinks in $S'_2$ per $y \in Y$, $U = T_{11}$ with $14$ sinks in $T_2$ per $u \in U$. Every independent set maximizing $|N^+_D(R')|$ contains $r$ ($|Y| = 47 > 46$), yet **both** $|K_1| = 155 > 153$ and $\min_W |Q(W)| = 165 > 153$ ($\mathrm{val}_{\mathrm{FSQK}} \ge 155/307 > 1/2$).

## 5. Verification Command
```bash
python3 scratch/sqk-lane-kls-y-peeling/verify_all.py
```
All 8 exact integer & `Fraction` tests pass with exit code 0.
