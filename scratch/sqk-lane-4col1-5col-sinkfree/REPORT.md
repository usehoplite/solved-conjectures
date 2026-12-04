# Sink-Free 4-Colorable + 1 Vertex, 5-Colorable, & Bipartite + Acyclic + IS: Upgrade A+B Frontier, Universal Reductions, and Disjoint Pair-Covering

## Executive Summary
Attacked the exact frontier left by Lane 81 (`scratch/sqk-lane-asym3okp-upgrade/REPORT.md`, finding `sc_fb8ce0fec512271111c3bd50c6ff2b25ba0396aa1bdc3716721637d7b4b0e593`), settling **all** sink-free / strongly connected Upgrade A+B questions across 4-colorable + 1 vertex, 5-colorable, $\le 3$-color-neighborhood 4-colorable + 1 vertex, and Bipartite + Acyclic + IS, while proving three new unconditional reduction/closure theorems (all valid for finite loopless digraphs including digons):

1. **REFUTED Sink-Free & Strongly Connected Oriented Upgrade A+B Across ALL Splits** via the **Oriented $C_3$-Drain Blowup** ($u \to p_u \to z_c$ into a 3-cycle $z_0 \to z_1 \to z_2 \to z_0$ with a single return arc $z_0 \to v$):
   - **`Min_4col1_SC_ori_0of18`** ($n=22$, oriented, sink-free, strongly connected, 4-colorable + 1 vertex): **`0/18`** across all 18 splits of Upgrade A+B (6 standard $A_3=\{r\}$, 6 $A_2=\{r\}$, 6 $A_1=\{r\}$).
   - **`CE23_5col_SC_ori`** ($n=23$, oriented, sink-free, strongly connected, 5-colorable): **`0/30`** across all 30 standard splits of Upgrade A+B.
   - **`CE20_5col_SC_digon`** ($n=20$, digons, sink-free, strongly connected, 5-colorable): **`0/30`** across all 30 standard splits of Upgrade A+B.
   - **`CE25_3col_Nminus_SC_ori_0of36`** ($n=25$, oriented, sink-free, strongly connected, 4-colorable + 1 vertex with $N^-(r)$ hitting $\le 3$ colors, zero in-arcs from $C_3$): **`0/36`** across all 36 splits of Upgrade A+B (all 18 standard/nonstandard splits PLUS all 18 splits using the acyclic OKP part $C_3 \cup \{r\}$), proving Lane 81's Theorem 2 ($\le 2$ colors) is sharp for Upgrade A+B.
   - **`CE27_BipAcycIS_SC_ori_0of6`** ($n=27$, oriented, sink-free, strongly connected, Bipartite + Acyclic + IS): **`0/6`** across all 6 ordered splits of Upgrade A+B (and Corollary 1.1).
2. **PROVED Three New Unconditional Theorems (Digons Allowed):**
   - **Theorem 1 (Universal Digon-Sink Reduction for Disjoint Pair-Covering, 5 lines, arbitrary $\chi$):** If $N^+(p) \subseteq N^-(p)$ (every out-arc of $p$ is a digon; generalizes both sinks $N^+(p)=\emptyset$ and digon-pendants $N^+(p)=N^-(p)=\{u\}$) and $D-p$ is source-free with Disjoint PC, so is $D$. Immediately kills all private-sink and private-digon obstructions (`D18_priv`, `D20_priv`, `D18_digon`, `CE20_5col_SC_digon`).
   - **Theorem 2 (Universal Source-Free OKP & Directed-Cycle Sink-Set Reduction for Disjoint PC & Two Disjoint QKs, 6 lines, arbitrary $\chi$):** If $\emptyset \neq S \subsetneq V(D)$ has zero arcs from $S$ to $V \setminus S$, $D[S]$ is either source-free OKP or a directed cycle $C_m$ ($m \ge 2$), and $D-S$ is source-free with Disjoint PC (resp. Two Disjoint QKs), then $D$ has Disjoint PC (resp. Two Disjoint QKs).
   - **Theorem 3 (Exact $A_1=\{r\}$ Closure Criterion for 4-Colorable + 1 Vertex, 3 lines):** On the split $A_1=\{r\}$, $A_2=C_a \cup C_b$, $A_3=C_c \cup C_d$, whenever $r \in U$ and $D[U]$ has an out-kernel $K_U$ containing $r$ (in particular whenever $N^-(r) \subseteq \tilde{A}_1' \cap N^+(W)$), $W' \subseteq A_3'$ is bipartite (OKP), so Theorem 3.2 unconditionally yields full Disjoint Pair-Covering.
3. **Disjoint Pair-Covering & Full FSQK $\le 1/2$ Remain 100% Unbroken:**
   - Every one of the 5 strongly connected Upgrade A+B obstructions above admits an explicit verified **Disjoint Pair-Covering** (hence Two Disjoint QKs, Full FSQK $\le 1/2$, and Plain WLQK $\ge 1/2$).
   - Exact rational (`Fraction`) Simplex LPs on the base witnesses give exact Full FSQK values well below $1/2$: `Base10_4col1_ori` ($1/5$), `Base10_5col_ori` ($1/5$), `Base_3col_Nminus_0of36` ($1/7$), `Base12_BipAcycIS_0of6_Thm32` ($1/6$).
   - Exact all-QK adversarial SA found **0 counterexamples** to Disjoint Pair-Covering across sink-free 4-colorable + 1 vertex ($n=9,11$), 5-colorable ($n=10,12$), and Bipartite + Acyclic + IS ($n=10,12$), both oriented and with digons.
   - **Sharpness Observation (`Min7_4col1_NoMinPC`, $n=7$, SC oriented 4-col+1v):** Inclusion-minimal QKs alone do **not** suffice for Disjoint Pair-Covering on 4-colorable + 1 vertex (3 minimal QKs, 0 minimal-QK Disjoint PC pairs; 7 total QKs, 6 Disjoint PC pairs using non-minimal QKs such as $\{1,6\}$ with $\{3,5\}$; exact Full FSQK $= 1/3$).

---

## 1. Proved Theorems (All Finite Loopless Digraphs, Digons Allowed)

### Theorem 1 — Universal Digon-Sink Reduction for Disjoint Pair-Covering
Let $D = (V, A)$ be a finite loopless source-free digraph, and let $p \in V$ satisfy $N^+_D(p) \subseteq N^-_D(p)$ (i.e. every out-arc of $p$ is a digon; this includes ordinary sinks $N^+(p) = \emptyset$ and digon-pendants $N^+(p) = N^-(p) = \{u\}$). If $D - p$ is source-free and admits Disjoint Pair-Covering $(Q_1, Q_2)$, then $D$ admits Disjoint Pair-Covering.

**Proof.** Since $D$ is source-free, pick $u \in N^-_D(p)$. Because $N^+_{D-p}[Q_1] \cup N^+_{D-p}[Q_2] = V \setminus \{p\}$, without loss of generality $u \in N^+_{D-p}[Q_1]$, so $p \in N^{+2}_D[Q_1]$ and $Q_1 \in \mathcal{Q}(D)$.
- If $N^-_D(p) \cap Q_2 \neq \emptyset$, then $p \in N^+_D[Q_2] \subseteq N^{+2}_D[Q_2]$, so $(Q_1, Q_2)$ is already a Disjoint Pair-Covering of $D$.
- If $N^-_D(p) \cap Q_2 = \emptyset$, then $N^+_D(p) \subseteq N^-_D(p)$ implies $N^+_D(p) \cap Q_2 = \emptyset$ as well; hence there are zero arcs in either direction between $p$ and $Q_2$. Setting $Q_2' := Q_2 \cup \{p\}$, $Q_2'$ is independent, disjoint from $Q_1$, 2-dominates $V$ (since $p \in Q_2'$), and satisfies $N^+_D[Q_1] \cup N^+_D[Q_2'] \supseteq (V \setminus \{p\}) \cup \{p\} = V$. $\square$

### Theorem 2 — Universal Source-Free OKP & Directed-Cycle Sink-Set Reduction
Let $D = (V, A)$ be a finite loopless source-free digraph, and let $\emptyset \neq S \subsetneq V$ be a sink set (zero arcs from $S$ to $V \setminus S$) such that $D[S]$ is either (a) source-free and OKP, or (b) a directed cycle $C_m$ ($m \ge 2$). If $D - S$ is source-free and admits Disjoint Pair-Covering (resp. Two Disjoint QKs) $(Q_1, Q_2)$, then $D$ admits Disjoint Pair-Covering (resp. Two Disjoint QKs).

**Proof.** Set $S_1 := S \setminus N^+_D(Q_1)$.
- **Case (a) ($D[S]$ source-free OKP):** Let $K_1$ be an out-kernel of $D[S_1]$, set $S_2 := (S \setminus K_1) \setminus N^+_D(Q_2)$, and let $K_2$ be an out-kernel of $D[S_2]$. Put $Q_1' := Q_1 \cup K_1$ and $Q_2' := Q_2 \cup K_2$. Clearly $Q_1' \cap Q_2' = \emptyset$, and both sets are independent because zero arcs leave $S$ and $K_i \subseteq S_i$ has no in-neighbors in $Q_i$. $Q_1'$ 1-dominates all of $S$, so $Q_1' \in \mathcal{Q}(D)$ and $N^+_D[Q_1'] \cup N^+_D[Q_2']$ covers $S$ (preserving Disjoint PC when $(Q_1, Q_2)$ is Disjoint PC). $Q_2'$ 1-dominates all of $S \setminus K_1$; for every $x \in K_1$, because $D[S]$ is source-free and $K_1$ is independent, $x$ has an in-neighbor $y \in S \setminus K_1 \subseteq N^+_D[Q_2']$, so $x \in N^{+2}_D[Q_2']$ and $Q_2' \in \mathcal{Q}(D)$.
- **Case (b) ($D[S] \cong C_m$, $m \ge 2$, odd $m = 2k+1$ since even $m$ is bipartite/OKP):**
  - If $S_1 = S$, put $K_1 := \{z_0, z_2, \dots, z_{2k-2}\}$ (independent, 1-dominates $S \setminus \{z_{2k}\}$, 2-dominates $z_{2k}$). Then $S \setminus K_1 \subsetneq C_m$ is acyclic (OKP); take an out-kernel $K_2$ of $S_2 := (S \setminus K_1) \setminus N^+_D(Q_2)$. Then $Q_2' = Q_2 \cup K_2$ 1-dominates all of $S \setminus K_1$ (covering $z_{2k}$ for pair-covering and 2-dominating every $z_{2i} \in K_1$ via $z_{2i-1}$).
  - If $S_1 \subsetneq S$, then $D[S_1]$ is acyclic (OKP); let $K_1$ be its out-kernel. If $K_1 \neq \emptyset$, $S \setminus K_1$ is acyclic (OKP), so the same construction gives $Q_1' = Q_1 \cup K_1$, $Q_2' = Q_2 \cup K_2$. If $K_1 = \emptyset$, then $S \subseteq N^+_D(Q_1)$ already, so taking any QK $Q_{S_2} \in \mathcal{Q}(D[S \setminus N^+_D(Q_2)])$ gives $Q_1' = Q_1$ and $Q_2' = Q_2 \cup Q_{S_2}$. $\square$

### Theorem 3 — Exact $A_1 = \{r\}$ Closure Criterion for 4-Colorable + 1 Vertex
Let $D = (C_1 \sqcup C_2 \sqcup C_3 \sqcup C_4) \sqcup \{r\}$ be a source-free 4-colorable + 1 vertex digraph. On the split $A_1 = \{r\}$, $A_2 = C_a \cup C_b$, $A_3 = C_c \cup C_d$ (with $\tilde{A}_1, \tilde{A}_2, \tilde{A}_1', A_3', W, U$ as in Lane 78/81), if $r \in U$ and $D[U]$ admits an out-kernel $K_U$ containing $r$ (in particular whenever $N^-_D(r) \subseteq \tilde{A}_1' \cap N^+_D(W)$, so $r$ is isolated in $D[U]$), then $W' = W \setminus N^+_D(K_U) \subseteq A_3'$ is bipartite (OKP), so $D[W']$ has an out-kernel and $D$ unconditionally admits Disjoint Pair-Covering.

**Proof.** Since $\tilde{A}_2 = A_2 \cap N^+_D(r) \subseteq N^+_D(r)$ and $r \in K_U$, we have $W' \cap \tilde{A}_2 = \emptyset$, hence $W' \subseteq A_3' \subseteq C_c \cup C_d$. Thus $D[W']$ is bipartite (OKP) and admits an out-kernel $K_{W'}$, closing $D$ by Lane 78 Theorem 3.2. $\square$

---

## 2. Strongly Connected Upgrade A+B Obstructions (Verified in `verify_all.py`)

| Witness | Class | $n$ | Properties | Upgrade A+B Score | Disjoint PC? | Closed by Thm 1? |
| :--- | :--- | :---: | :--- | :---: | :---: | :---: |
| `Min_4col1_SC_ori_0of18` | 4-col+1v | 22 | Oriented, Sink-free, SC | **`0/18`** (all 18 splits) | Yes (verified) | No ($C_3$-drain) |
| `CE23_5col_SC_ori` | 5-col | 23 | Oriented, Sink-free, SC | **`0/30`** (all 30 std splits) | Yes (verified) | No ($C_3$-drain) |
| `CE20_5col_SC_digon` | 5-col | 20 | Digons, Sink-free, SC | **`0/30`** (all 30 std splits) | Yes (verified) | **Yes** (digon-sinks 10..19) |
| `CE25_3col_Nminus_SC_ori_0of36` | 4-col+1v ($N^-(r)$ misses $C_3$) | 25 | Oriented, Sink-free, SC | **`0/36`** (all 36 splits incl. $C_3 \cup \{r\}$) | Yes (verified) | No ($C_3$-drain) |
| `CE27_BipAcycIS_SC_ori_0of6` | Bipartite + Acyclic + IS | 27 | Oriented, Sink-free, SC | **`0/6`** (all 6 ordered splits) | Yes (verified) | No ($C_3$-drain) |

## 3. Exact Verification Artifacts
- `scratch/sqk-lane-4col1-5col-sinkfree/verify_all.py`: Zero-dependency Python 3 exact integer + `Fraction` verifier (3/3 suites pass, exit 0).
- C++17 search & verification harnesses: `attack_sinkfree_upgA.cpp`, `test_sinkfree_blowups.cpp`, `test_drain_and_sc.cpp`, `probe_3color_and_bip_acyc_is.cpp`, `deep_probes.cpp`, `probe_finish_obstructions.cpp`, `diag_pc_and_nplus.cpp`, `inspect_nplus_2of36.cpp`, `sa_disj_pc_and_5col90.cpp`, `extract_disj_pc_ces.cpp`, `test_exact_disj_pc_sa.cpp`.
