# SQK Lane 171 — Unconditional Strong $P(D)$ Closure for 2-OKP / 2-Acyclic / $\Delta^- \le 2$ / $\Delta^+ \le 2$, Audit of Lane 167, and $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$

All work is confined to `scratch/sqk-lane-seal-alpha2-and-d2-strongP/` (zero tracked repository or Lean modifications). Every theorem, constructive algorithm, and witness below is verified with exact integer and `fractions.Fraction` arithmetic in `verify_all.py` (exit code 0).

---

## 1. Independent Mathematical Audit of Lane 167 (`sc_28aa9e17b5566744e6feafd6e68e0a2c548c6b7b36ce5b190d8464fbdbf7e25f`)

All five theorems from Lane 167 are independently re-proved and verified **100% airtight** across digons, sinks, zero weights, and disconnected/non-SC digraphs:

| Theorem | Statement | Audit Verdict & Verification |
| :--- | :--- | :--- |
| **Thm 2.B** | Generalized Heavy-IS $B(I)$-closure; 1-QK-only $D[B(I)]$ has a unique source SCC; $D[B(I)]$ can be non-semicomplete ($H_3$, SC $H_5$). | **100% Airtight.** Verified $H_3$ and SC $H_5$ (non-semicomplete, 1-QK-only); proved unique source SCC via independent union of QKs of two distinct source SCCs. |
| **Thm 2.C** | Unguarded R3 collapse on winning QKs + 3-line Source-SCC Reduction for Plain WLQK $\ge 1/2$ (all $\alpha$). | **100% Airtight.** Re-proved with $U = C \cup N^+_D[Q_C]$ and $D' = D - U$: $w(N^+_D[Q_C]) \ge w(U)/2$ and $N^+_D[Q_C] \cap N^+_{D'}[Q'] = \emptyset$ gives $w(N^+_D[Q_C \cup Q']) \ge W/2$. Verified on 40+ reducible digon/sink/zero-weight instances. |
| **Thm 3.1** | Out-Neighborhood Avoidance: every finite loopless digraph $D$ and vertex $v$ admits a QK $Q$ with $Q \cap N^+_D(v) = \emptyset$. | **100% Airtight** (holds even without source-freeness!). Let $Q_R$ be any QK of $R = D - N^+_D[v]$; take $Q = Q_R$ if $Q_R \cap N^-_D(v) \neq \emptyset$, else $Q = \{v\} \cup Q_R$. Verified across 100 digraphs (all vertices). |
| **Thm 3.2** | 6-line Universal Sink-Deletion Preservation of Strong $P(D)$ + exact equivalence $D_0^+$ has 2 disjoint QKs $\iff$ Strong $P(D_0)$ (preserving $\Delta^-$ and $\vec{\chi}$). | **100% Airtight.** For sink $z$ with $u \in N^-_D(z)$, WLOG $u \in N^+_{D'}[Q'_1]$ (so $Q'_1$ 2-reaches $z$); set $Q_1 = Q'_1$ and $Q_2 = Q'_2$ if $N^-_D(z) \cap Q'_2 \neq \emptyset$ else $Q'_2 \cup \{z\}$. Verified on 50+ instances including exact $D_0^+$ projection. |
| **Thm 3.3** | Semicomplete + 3 Sinks with $\alpha(D) \le 3$ (arbitrary digons) has 2 disjoint QKs. | **100% Airtight.** Every king $u_1$ of $T$ hits $\ge 1$ sink (by $\alpha \le 3$), so $|Z \setminus N^{+,2}_D[u_1]| \le 2$; if 1 or 2 missed sinks, picking $w_1 \to w_2$ in $T$ and taking a king $u_2$ of $T[B(\{w_1\})]$ (or $w_1$ itself) yields a king $u_2 \neq u_1$ 2-reaching both missed sinks. Verified on 80+ digon instances. |

---

## 2. Target 3 (Landmark Closure): Unconditional Strong $P(D)$ for ALL 2-OKP, 2-Acyclic, $\Delta^-(D) \le 2$, and $\Delta^+(D) \le 2$ Digraphs

Recall that a source-free digraph $D = (V, A)$ satisfies **Strong $P(D)$** if it admits two vertex-disjoint quasi-kernels $Q_1, Q_2$ with $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$. Notice immediately:
$$\text{Strong } P(D) \implies \text{2-Disjoint-QKs},\; \mathrm{StrongSim}(D) \text{ (via } \tfrac{1}{2}Q_1 + \tfrac{1}{2}Q_2\text{)},\; \mathrm{WSQK}(D),\; \text{Plain WLQK} \ge \tfrac{1}{2},\; \text{Full Integral SQK } (|Q| \le \lfloor n/2 \rfloor).$$

### Lemma 3.A (SCC Composition of OKP and 2-OKP)
1. A finite loopless digraph $H$ is out-kernel-perfect (OKP) if and only if every strongly connected component (SCC) of $H$ is OKP.
2. Consequently, a finite loopless digraph $D$ is **2-OKP** if and only if every SCC of $D$ is 2-OKP.
3. Every bidirected (symmetric) graph — in particular every bidirected odd cycle $\overleftrightarrow{C_{2k+1}}$ ($k \ge 1$) — is **1-OKP** (every maximal independent set of an induced subdigraph is an out-kernel).

**Proof.**
1. ($\Leftarrow$) Let $H' \subseteq H$ be any induced subdigraph, with SCCs $T_1, \dots, T_m$ in topological order (arcs only go from $T_j$ to $T_i$ with $j < i$). Each $T_i$ is an induced subdigraph of an SCC of $H$, hence OKP. Inductively let $U_i = T_i \setminus N^+_{H'}(\bigcup_{j<i} K_j)$ and let $K_i$ be an out-kernel of $H'[U_i]$. Then $K = \bigcup_i K_i$ is independent (no forward arcs by deletion of $N^+_{H'}$, no backward arcs by topological order) and 1-dominates all of $H'$.
2. Partition each SCC $C_r = A_{r,1} \sqcup A_{r,2}$ into two OKP parts and set $A_1 = \bigsqcup_r A_{r,1}$, $A_2 = \bigsqcup_r A_{r,2}$. Every SCC of $D[A_i]$ lies inside some $D[A_{r,i}]$, hence is OKP; by (1), $D[A_1]$ and $D[A_2]$ are OKP.
3. In any symmetric graph, if $K$ is a maximal independent set, every $v \notin K$ is adjacent to some $u \in K$, hence $u \to v$, so $N^+[K] = V$. $\square$

### Lemma 3.B (Two-Set Lemma 2.2a+ — Self-Contained 12-Line Shift+OKP-Pair Proof)
Every finite loopless 2-OKP digraph $R = (V, A)$ with partition $V = A_1 \sqcup A_2$ admits two vertex-disjoint independent sets $Q_1, Q_2 \subseteq V$ such that $Q_1$ 2-reaches $V$, $Q_2$ 2-reaches $V \setminus \mathrm{Src}(R)$, and $N^+_R[Q_1] \cup N^+_R[Q_2] = V$. In particular, **every source-free 2-OKP digraph satisfies Strong $P(R)$**.

**Proof.**
1. **Shift:** Set $X := A_2 \setminus N^+_R(A_1)$, $\tilde{A}_1 := A_1 \cup X$, $\tilde{A}_2 := A_2 \setminus X \subseteq N^+_R(\tilde{A}_1)$. Both $\tilde{A}_1, \tilde{A}_2$ are OKP: $\tilde{A}_2 \subseteq A_2$, and for any $S \subseteq \tilde{A}_1$, taking an out-kernel $K_X$ of $R[S \cap X]$ and an out-kernel $K_1$ of $R[(S \cap A_1) \setminus N^+_R(K_X)]$ yields an out-kernel $K_X \cup K_1$ of $R[S]$ (no arc from $A_1$ to $X$ by definition of $X$).
2. **Construct $Q_1$:** Let $U := \tilde{A}_1 \setminus N^+_R(\tilde{A}_2)$, $K_U := \mathrm{OK}(R[U])$, $W' := \tilde{A}_2 \setminus N^+_R(K_U)$, $K_{W'} := \mathrm{OK}(R[W'])$, and $Q_1 := K_U \cup K_{W'}$.
   - $Q_1$ is independent (no arc from $K_U$ to $W'$ by definition; no arc from $\tilde{A}_2$ to $U$ by definition).
   - $U \cup \tilde{A}_2 \subseteq N^+_R[Q_1]$, and $\tilde{A}_1 \setminus U \subseteq N^+_R(\tilde{A}_2) \subseteq N^{+,2}_R[Q_1]$, so $Q_1$ 2-reaches $V$.
3. **Construct $Q_2$:** Let $B_1 := \tilde{A}_1 \setminus K_U$, $Y := \tilde{A}_2 \setminus K_{W'}$, $Y_0 := Y \setminus N^+_R(B_1)$, $K_{Y_0} := \mathrm{OK}(R[Y_0])$, $B_1' := B_1 \setminus N^+_R(K_{Y_0})$, $K_{B_1'} := \mathrm{OK}(R[B_1'])$, and $Q_2 := K_{Y_0} \cup K_{B_1'}$.
   - $Q_1 \cap Q_2 = \emptyset$ (since $Q_2 \subseteq B_1 \cup Y = V \setminus Q_1$), and $Q_2$ is independent.
   - $B_1 \cup Y_0 \subseteq N^+_R[Q_2]$. Together with $K_U \cup \tilde{A}_2 \subseteq N^+_R[Q_1]$, we obtain $N^+_R[Q_1] \cup N^+_R[Q_2] = V$.
   - Every $v \in Y \setminus Y_0$ lies in $N^+_R(B_1) \subseteq N^{+,2}_R[Q_2]$. Every $v \in K_{W'} \subseteq \tilde{A}_2 \setminus N^+_R(K_U)$ has an in-neighbor in $\tilde{A}_1 \setminus K_U = B_1$ (as $\tilde{A}_2 \subseteq N^+_R(\tilde{A}_1)$), so $v \in N^{+,2}_R[Q_2]$. Every $v \in K_U \setminus \mathrm{Src}(R)$ has an in-neighbor outside $\tilde{A}_2$ (since $K_U \subseteq U$) and outside $K_U$ (independence), hence in $B_1 \subseteq N^+_R[Q_2]$, so $v \in N^{+,2}_R[Q_2]$. $\square$

### Theorem 3.C (Universal 2-OKP & Strong $P(D)$ Closure for $\Delta^-(D) \le 2$ and $\Delta^+(D) \le 2$)
Every finite loopless digraph $D$ with $\Delta^-(D) \le 2$ **or** $\Delta^+(D) \le 2$ (arbitrary digons, arbitrary sinks, arbitrary SCC structure) is **2-OKP**.
Consequently, **every finite loopless source-free digraph $D$ in any of the following classes unconditionally satisfies Strong $P(D)$, 2-Disjoint-QKs, $\mathrm{StrongSim}(D)$, $\mathrm{WSQK}(D)$, Plain WLQK $\ge 1/2$, and Full Integral SQK ($|Q| \le \lfloor n/2 \rfloor$):**
1. ALL 2-OKP digraphs (including ALL 2-acyclic digraphs $\vec{\chi}(D) \le 2$, ALL 4-colorable digraphs, ALL 2-bipartite digraphs);
2. ALL $\Delta^-(D) \le 2$ digraphs;
3. ALL $\Delta^+(D) \le 2$ digraphs;
4. ALL digraphs whose sink-free core $D_{\mathrm{core}}$ belongs to any of (1)–(3) (via Universal Sink-Deletion Preservation of Strong $P(D)$).

**Proof.**
Suppose for contradiction there exists a minimum-order non-2-OKP digraph $H$ with $\Delta^-(H) \le 2$ (the $\Delta^+(H) \le 2$ case is symmetric by reversing arcs for $\vec{\chi}$ and using the identical sink/source OKP lemmas below).
- By Lemma 3.A(2), $H$ is strongly connected; by Lemma 3.A(3), $H \not\cong \overleftrightarrow{C_{2k+1}}$ ($k \ge 1$).
- Every vertex $v \in V(H)$ has $d^-_H(v) = 2$: if $d^-_H(v) \le 1$, then $H - v = A_1 \sqcup A_2$ is 2-OKP by minimality; placing $v$ into a part $A_i$ with $N^-_H(v) \cap A_i = \emptyset$ makes $v$ a source in every induced subdigraph of $H[A_i \cup \{v\}]$ containing $v$, preserving OKP.
- Every vertex $v \in V(H)$ has $d^+_H(v) \ge 2$: if $d^+_H(v) \le 1$, placing $v$ into a part $A_i$ of $H - v$ with $N^+_H(v) \cap A_i = \emptyset$ makes $v$ a sink in every induced subdigraph of $H[A_i \cup \{v\}]$ containing $v$, which also preserves OKP (given an out-kernel $K'$ of $S \setminus \{v\}$, take $K'$ if $N^-(v) \cap K' \neq \emptyset$ else $K' \cup \{v\}$).
- Since $\sum_v d^-_H(v) = \sum_v d^+_H(v)$, every vertex of $H$ satisfies $d^-_H(v) = d^+_H(v) = 2$.
- By Mohar's Dichromatic Brooks Theorem (Mohar 2010, Theorem 2.3) for 2-regular strongly connected digraphs, since $H \not\cong \overleftrightarrow{C_{2k+1}}$, $\vec{\chi}(H) \le 2$, so $H$ is 2-acyclic, hence 2-OKP — contradiction.

Applying Lemma 3.B directly to any source-free $D$ in (1)–(3) (and iterating Lane 167 Thm 3.2 for (4)) yields Strong $P(D)$ unconditionally. $\square$

### Frontier Beyond $\Delta^+, \Delta^- \le 2$ and $\alpha \le 2$
- **Strong $P(D)$ FAILS for $\Delta^+ \le 3$, $\Delta^- \le 3$, and $\alpha \le 1, 2, 3$:**
  - The Paley tournament $P_7$ ($n = 7$, $\Delta^+ = \Delta^- = 3$, $\alpha = 1$) has 7 singleton QKs, 21 disjoint QK pairs, and **0 Strong $P(D)$ pairs** (every pair covers $6 < 7$ vertices).
  - Exact non-semicomplete $\alpha = 3$ witness `W11_a3_noStrongP` ($n = 11$, source-free, $\alpha = 3$): 94 disjoint QK pairs, **0 Strong $P(D)$ pairs** (verified exhaustively over all QKs in `verify_all.py`).
- **2-Disjoint-QKs for $\Delta^+(D) \le 3$ and $\alpha(D) \le 3$ (Empirical Frontier, NOT a proof):**
  - Targeted C++17 SA (`sa_disj_d3_a3.cpp`, `timeout 30s`) found **0 failures** across **480,000** source-free $\Delta^+(D) \le 3$ evaluations ($n = 9 \dots 16$, sink-free and sink-bearing) and **291,500** source-free $\alpha(D) \le 3$ evaluations ($n = 7 \dots 14$). Note that 2-Disjoint-QKs already fails for $\Delta^-(D) \le 3$ via $P_7^+$ ($n = 14$, $\Delta^+ = 4, \alpha = 7$).

---

## 3. Target 2: $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$ & $\mathrm{Sim}(D)$

### New Theorem 2.1 (Lex-Max Heavy-IS Semicomplete-$B(I^*)$ Theorem)
Let $D = (V, A)$ be any finite loopless digraph with $\alpha(D) \le 2$ (arbitrary digons & sinks) and $w : V \to \mathbb{R}_{\ge 0}$ with $W = \sum_v w(v) > 0$. Let $I^*$ maximize $(w(N^+_D[I]), |N^+_D[I]|)$ lexicographically over all independent sets $I$ of $D$ ($|I| \le 2$). Then:
1. $w(N^+_D[I^*]) > W/2$.
2. If $I^*$ is not a QK of $D$, then $B(I^*) := V \setminus N^{+,2}_D[I^*]$ is **semicomplete** ($\alpha(D[B(I^*)]) = 1$).
3. Every $b \in B(I^*)$ satisfies $N^-_D(b) \cap N^+_D[I^*] = \emptyset$ and $A_0(b) := N^+_D[I^*] \setminus N^+_D(b) \neq \emptyset$ (with $D[A_0(b)]$ semicomplete).

**Proof.**
1. Define $\Psi(v) := w(N^+_D[v]) + \frac{1}{2} w(M(v))$. Summing over all unordered pairs gives
   $$\sum_{v \in V} w(v)\Psi(v) = \frac{W^2}{2} + \frac{1}{2}\sum_{v \in V} w(v)^2 + \sum_{\{u,v\} \text{ digon}} w(u)w(v) > \frac{W^2}{2},$$
   so $\max_v \Psi(v) > W/2$. For $v^*$ maximizing $\Psi$, either $M(v^*) = \emptyset$ (take $I_0 = \{v^*\}$) or $D[M(v^*)]$ is semicomplete and its max-out-weight vertex $u^*$ satisfies $w(N^+_D[u^*] \cap M(v^*)) \ge w(M(v^*))/2$, giving $w(N^+_D[\{v^*, u^*\}]) \ge \Psi(v^*) > W/2$. Thus $w(N^+_D[I^*]) \ge w(N^+_D[I_0]) > W/2$.
2. Suppose $\{b_1, b_2\} \subseteq B(I^*)$ were independent. Since no arc goes from $N^+_D[I^*]$ to $B(I^*)$ and $\alpha(D) \le 2$, every $y \in N^+_D[I^*]$ must have an arc from $b_1$ or $b_2$, so $N^+_D[I^*] \cup \{b_1, b_2\} \subseteq N^+_D[\{b_1, b_2\}]$, contradicting the lexicographic maximality of $I^*$.
3. Similarly, if $A_0(b) = \emptyset$ then $N^+_D[I^*] \cup \{b\} \subseteq N^+_D[b]$, contradicting maximality of $I^*$. Since $A_0(b) \subseteq M(b)$ and $\alpha(D) \le 2$, $D[A_0(b)]$ is semicomplete. $\square$

*Significance:* Strictly strengthens Lane 163 Thm 2.A and Lane 167 Thm 2.B by eliminating all non-semicomplete 1-QK-only $D[B(I^*)]$ obstructions ($H_3, H_5$). Verified across 2.4M SA evaluations (`probe_lexmax_istar.cpp`: 47,678 non-QK $I^*$, 0 non-semicomplete $B(I^*)$) and 300 exact `Fraction` instances in `verify_all.py`.

### New Theorem 2.2 (Non-$V_{\mathrm{QK}}$ In-Domination Lemma)
For any $\alpha(D) \le 2$ digraph $D$ and any vertex $v \notin V_{\mathrm{QK}}$, every 1-QK $b$ of $D[B(\{v\})]$ must satisfy $b \to v$.

**Proof.** Since $b \in B(\{v\})$, $v \not\to b$. If $b \not\to v$, then $\{v, b\}$ is independent and 2-reaches both $V \setminus B(\{v\})$ (via $v$) and $B(\{v\})$ (via $b$), making $\{v, b\} \in \mathrm{QK}(D)$, contradicting $v \notin V_{\mathrm{QK}}$. $\square$

### Sharp Refutations of Restricted $B$-QK Mechanisms & Empirical Frontier
| Mechanism Tested | Result | Exact Witness / Empirical Bound |
| :--- | :--- | :--- |
| `max(Phi_QK, B2-QK) >= W/2` (size-2 $I \in E_{\mathrm{nonQK}}$ only) | **REFUTED** | `W7_break_B2` ($n=7$, $w=[8,11,7,5,0,2,0]$): exact `31/66 < 1/2` (`B12 = 25/33`). |
| `max(Phi_QK, B(I*)-QK) >= W/2` ($\Psi$-maximizer $I^*$ only) | **REFUTED** | `W7_break_BIstar` ($n=7$, strictly positive $w=[11,9,8,7,2,1,1]$): exact `37/78 < 1/2` (`B12 = 31/39`). |
| `max(Phi_QK, B12-QK) >= W/2` (size-1 and size-2 non-QK $I$) | **0 breaks** (open) | 2.25M general SA (`n=7..9`) + 4.05M small-support $k=3,5$ SA (`n=8..12`): exact tight boundary `1/2` at `W8_tight_PB` (`B12=0`, `max_QK=1`); $k=3 \implies 2/3$, $k=5 \implies 3/5$. |
| Full Plain WLQK $\ge 1/2$ (`max_{Q in QK} w(N^+[Q]) / W`) | **0 breaks** (open) | Minimum observed in SA (`n=7..9`, 675k evals): `0.608379` (well above `1/2`). |

Proving full Plain WLQK $\ge 1/2$ unconditionally for strongly connected $\alpha(D) \le 2$ digraphs when $I^*$ is not a QK (with $D[B(I^*)]$ semicomplete by New Thm 2.1) remains open.

---

## 4. Artifacts & Reproducibility
- `verify_all.py`: exact integer/`Fraction` verification of Suites 1–3 (exits 0).
- `probe_alpha2_tight.cpp`, `diag_alpha2_mechanism.cpp`, `probe_lexmax_istar.cpp`, `attack_phi_b12_support3.cpp`, `dump_w7_breaks.cpp`: Target 2 C++17 probes (all run under `timeout 30s`).
- `sa_frontier_d3_a3.cpp`, `sa_disj_d3_a3.cpp`: Target 3 frontier C++17 SA probes (all run under `timeout 30s`).
