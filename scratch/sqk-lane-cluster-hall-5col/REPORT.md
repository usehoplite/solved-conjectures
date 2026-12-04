# Distance-Cluster Hall Replacement (`C_Hk`, `Hd3_any`, Tight `H2_allmin`) & 5-Colorable Remainder / Lemma-1 Lift

## Summary of Results

| Target / Conjecture | Verdict | Exact Evidence / Minimal Witness |
|---|---|---|
| **Distance-4 Cluster-Hall Replacement (`C_H2` on proper clusters)** | **PROVED (unconditional, incl. digons)** | Theorem 1: under SQK($< n$), every proper dist-$\le 4$ cluster $A \subsetneq Q^*$ of a minimum QK has source-free $H = D[A \cup B_{\le 2}(A)]$, zero orphaned 2-step targets, automatic independence with $Q^* \setminus A$, and $\lvert B_{\le 2}(A)\rvert \ge \lvert A\rvert$. Hence `C_H2_allmin` $\iff$ `C_H3_allmin` $\iff$ Full Integral SQK. |
| **`C_H1_allmin` & `C_H1_anymin`** | **REFUTED (oriented & SC oriented)** | `CH1_CE(2,4)` ($n=21$, ori sf, 13/20 min QKs fail); `CH1_CE(2,5)` ($n=24$, ori sf, **16/16** min QKs fail); `SC_CH1_CE(3,6)` ($n=29$, **SC ori**, **19/19** min QKs fail). |
| **`C_H1_any`** | **SURVIVES (0 failures)** | 0 failures across `T_k`, `SC_Bridge_Tk`, `CH1_CE`, `SC_CH1_CE`, 2/3-level petals, `CoupledHub`, and SA ($n=8..14$). |
| **`Hd3_any`** | **SURVIVES (0 failures)** | 0 failures across `T_k`, `SC_Bridge_Tk`, 2/3-level petals up to $n=30$, `CoupledHub(b, sub)` up to $n=30$, `CH1_CE`, and `SC_CH1_CE`. |
| **Tight-Digraph `H2_allmin` & `Hd2_allmin`** | **SURVIVES (0/29,840 fails) + Partial Theorem** | 0 failures across 29,840 seeded tight digraphs ($n=7,9,11,13$, ori & digons). Proved: V1D-SQK($n-2$) excludes any vertex with $\ge 2$ sink leaves in any tight oriented digraph of order $n$. |
| **Lemma-1 Lift for 5-Colorable Remainder / WLQK** | **REFUTED (exact minimal obstructions)** | 1-step CL lift fails already on $C_3$ ($n=3, \chi=3$, $w=(1,1,10)$: $11/12 \to 1/6 < 1/2$) and in 626/6,000 weighted 5-col trials ($n=7..10$) even with optimal $Q'$ (exact 7v witness: $33/69 = 11/23 < 1/2$). 2-step unblocked lift fails independence already on $C_4$ ($n=4, \chi=2$). |
| **4- & 5-Colorable Bipartite / Out-Kernel Remainder** | **SURVIVES (0 failures)** | 0 failures across SA ($4$-col $n=12,16$; $5$-col $n=16,20,22$; `min_bip` $\ge 1, 2, 4, 5$) and 0/6,000 weighted `WLQK < 1/2` failures. |

---

## Target 1 — Distance-Cluster Hall & Local Replacement Engine

### 1.1 Theorem 1 (Distance-4 Cluster-Hall Local Replacement Theorem)

**Theorem 1 (Unconditional, incl. digons).** Let $D = (V, A)$ be a finite loopless source-free digraph of order $n$, and assume Full Integral SQK holds for all source-free digraphs of order $< n$. Let $Q^* \in \mathcal{Q}(D)$ be a minimum-cardinality quasi-kernel of $D$, and let $A \subsetneq Q^*$ be any nonempty proper subset with $\mathrm{dist}_{\mathrm{undir}}(A, Q^* \setminus A) \ge 5$ (in particular, any proper distance-$\le 4$ cluster of $Q^*$). Set $V_H := A \cup B_{\le 2}(A) = N^{\le 2}_{\mathrm{undir}}[A]$ and $H := D[V_H]$. Then:
1. $H$ is **source-free** and $\lvert V_H\rvert < n$;
2. $N^{\le 2}_D[A] \subseteq V_H$ (zero orphaned 2-step targets);
3. $\mathrm{dist}_{\mathrm{undir}}(V_H, Q^* \setminus A) \ge 3$ (no arcs between $V_H$ and $Q^* \setminus A$);
4. $\lvert B_{\le 2}(A)\rvert \ge \lvert A\rvert$.

**Proof.**
- *Source-freeness of $H$:* Every $v \in A \cup B_1(A)$ has $N^-_D(v) \subseteq N^{\le 2}_{\mathrm{undir}}[A] = V_H$, so $N^-_H(v) = N^-_D(v) \neq \emptyset$. For $v \in B_2(A)$, since $Q^* \in \mathcal{Q}(D)$ there is $q \in Q^*$ with a directed path $q \to \dots \to v$ of length $\le 2$, so $\mathrm{dist}_{\mathrm{undir}}(q, v) \le 2$. If $q \in Q^* \setminus A$, then $\mathrm{dist}_{\mathrm{undir}}(q, A) \le \mathrm{dist}_{\mathrm{undir}}(q, v) + \mathrm{dist}_{\mathrm{undir}}(v, A) \le 2 + 2 = 4$, contradicting $\mathrm{dist}_{\mathrm{undir}}(A, Q^* \setminus A) \ge 5$. Hence $q \in A$; since $\mathrm{dist}_{\mathrm{undir}}(v, A) = 2$, the path must be $q \to w \to v$ with $w \in B_1(A) \subseteq V_H$, so $w \in N^-_H(v) \neq \emptyset$.
- *Order $< n$:* Since $Q^* \setminus A \neq \emptyset$ is disjoint from $V_H$, $\lvert V_H\rvert \le n - \lvert Q^* \setminus A\rvert < n$.
- *Local replacement:* Suppose $\lvert B_{\le 2}(A)\rvert < \lvert A\rvert$. Then $\lvert V_H\rvert = \lvert A\rvert + \lvert B_{\le 2}(A)\rvert \le 2\lvert A\rvert - 1$. By SQK($< n$) on $H$, there exists $Q_H \in \mathcal{Q}(H)$ with $\lvert Q_H\rvert \le \lfloor \lvert V_H\rvert/2\rfloor \le \lvert A\rvert - 1$. Define $Q' := (Q^* \setminus A) \cup Q_H$. By (3), no arcs join $Q_H \subseteq V_H$ and $Q^* \setminus A$, so $Q'$ is independent. Every $v \in V_H$ is 2-dominated by $Q_H$ in $H$ (hence in $D$), and every $v \notin V_H$ has $\mathrm{dist}_{\mathrm{undir}}(v, A) \ge 3$ so cannot be 2-dominated by $A$, hence is 2-dominated by $Q^* \setminus A \subseteq Q'$. Thus $Q' \in \mathcal{Q}(D)$ with $\lvert Q'\rvert = \lvert Q^*\rvert - \lvert A\rvert + \lvert Q_H\rvert < \lvert Q^*\rvert$, contradicting minimality of $Q^*$. $\blacksquare$

**Corollary 1A (Exact Equivalence).** Full Integral SQK($\le n$) $\iff$ `C_H2_allmin`($\le n$) $\iff$ `C_H3_allmin`($\le n$).

**Corollary 1B (Cluster-Connectedness of Minimal Counterexamples).** In any minimum-order counterexample $D$ to Full Integral SQK, every minimum QK $Q^*$ must form a **single** distance-$\le 4$ cluster.

### 1.2 Sharp Boundary Obstruction at $k = 1$: Refutation of `C_H1_allmin` & `C_H1_anymin`

At $k = 1$, $H_1 = D[A \cup B_{\le 1}(A)]$ fails local replacement because of **orphaned 2-step targets** in $B_2(A)$. Exploiting this exact obstruction yields explicit oriented and strongly connected oriented counterexamples:
- **`CH1_CE(m, k)`**: $B^+ = \{0,1,2\}$ ($C_3$), $B^- = \{3\}$ with $0,1,2 \to 3$; $A = \{a_0, \dots, a_{2+m}\}$ with $a_i \to i$ ($i \in \{0,1,2\}$), blocking arcs $0 \to a_2, 1 \to a_0, 2 \to a_1$, and $3 \to a_j$ for all $j$; each $i \in \{0,1,2\}$ has $k$ sink leaves $x_{i,1..k}$.
  - `CH1_CE(2, 4)` ($n = 21$, oriented, sf): $\gamma_{QK} = 5$; 13/20 min QKs fail `C_H1` (refutes `C_H1_allmin`).
  - `CH1_CE(2, 5)` ($n = 24$, oriented, sf): $\gamma_{QK} = 5$; **16/16** min QKs fail `C_H1` (refutes `C_H1_anymin`); `C_H1_any` and `Hd3_any` hold.
- **`SC_CH1_CE(3, 6)`** ($n = 29$, **strongly connected oriented**): adds return hub $r$ with $a_j \to r$, $x_{i,t} \to r$, and $r \to 3$. $\gamma_{QK} = 6$; **19/19** min QKs fail `C_H1` (refutes SC `C_H1_anymin`); `C_H1_any` holds (3/40 QKs of size $\le 7$).

### 1.3 `Hd3_any` & Tight-Digraph `H2_allmin`
- **`Hd3_any`**: 0 failures across `T_k`, `SC_Bridge_Tk`, 2-level and 3-level petals (`3level_C3(1,2,3)` $n=30$), `CoupledHub(b, sub)` up to $n=30$, `CH1_CE`, and `SC_CH1_CE`.
- **Tight-Digraph `H2_allmin` & `Hd2_allmin`**: 0 failures across **29,840** seeded tight digraphs ($n = 7, 9, 11, 13$, both oriented and with digons).
- **Proposition (V1D-SQK Sink-Leaf Exclusion in Tight Oriented Digraphs):** If V1D-SQK holds at order $n - 2$, then no tight oriented source-free digraph of order $n$ ($\gamma_{QK} = \lfloor n/2\rfloor$) has a vertex $b$ with $\ge 2$ sink leaves $a_1, a_2$: deleting $\{a_1, a_2\}$ preserves source-freeness (no digons), and V1D-SQK on $(D - \{a_1, a_2\}, b)$ yields $Q' \in \mathcal{Q}(D - \{a_1, a_2\})$ with $\lvert Q'\rvert \le \lfloor n/2\rfloor - 1$ and $b \in N^+[Q']$, which 2-dominates $\{a_1, a_2\}$ and contradicts tightness.

---

## Target 2 — 5-Colorable Remainder & Lemma-1 Lift Obstruction

1. **Exact Minimal Obstructions to Lemma-1 Lifting:**
   - **1-Step CL Lift ($Q = Q' \cup (S \setminus N^+(Q'))$, $Q' \in \mathcal{Q}(D[V \setminus N^+[S]])$):** Fails $w(N^+[Q]) \ge w(V)/2$ already on **$C_3$** ($n = 3$, $\chi = 3$, SC oriented) with weights $w = (1, 1, 10)$ ($W = 12$): Lemma 1 selects $S = \{1\}$ ($w(N^+[S])/W = 11/12 > 1/2$), leaving unique $Q' = \{0\}$; pruning $1$ gives $Q = \{0\}$ with $w(N^+[Q])/W = 2/12 = 1/6 < 1/2$. Across 6,000 random weighted 5-colorable digraphs ($n = 7, 8, 10$), optimizing over **all** $Q' \in \mathcal{Q}(D[V \setminus N^+[S]])$ still fails in **626/6,000** trials (exact 7-vertex 5-colorable oriented witness `masks = [66, 48, 3, 7, 64, 12, 40]`, `w = [11, 5, 7, 16, 1, 20, 9]`: best lift achieves $33/69 = 11/23 < 1/2$, while full `WLQK >= 1/2` holds).
   - **2-Step Unblocked Lift ($F(S) = S \cup Q'$, $Q' \in \mathcal{Q}(D[V \setminus N^{\le 2}[S]])$):** Fails independence already on **$C_4$** ($n = 4$, $\chi = 2$, bipartite SC oriented), because $3 \in V \setminus N^{\le 2}[0]$ has arc $3 \to 0$ blocking $S = \{0\}$.
   - **Conclusion:** Lane 56's Lemma 1 alone cannot close the 5-colorable remainder via either the 1-step CL lift (pruning loses 1-domination weight even at $\chi = 3$) or the 2-step unblocked lift (blocking occurs even at $\chi = 2$).
2. **Status of 4- & 5-Colorable Bipartite / Out-Kernel Remainder:**
   - Both 4-colorable ($n = 12, 16$) and 5-colorable ($n = 16, 20, 22$) Bipartite / Out-Kernel Remainder survived all SA attacks with **0 failures** (`min_bip >= 1` for 4-col, `min_bip >= 2` for 5-col), and `ALL-QK WLQK >= 1/2` had **0/6,000** failures on weighted 5-colorable digraphs.

---

## Verification
Run `python3 scratch/sqk-lane-cluster-hall-5col/verify_all.py` (exact integer and `Fraction` arithmetic; all 4 suites pass, exit 0).
