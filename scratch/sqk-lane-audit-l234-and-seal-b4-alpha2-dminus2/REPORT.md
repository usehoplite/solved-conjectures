# SQK Lane 238 Report: Independent Audit of Lane 234, $|B|=4, \alpha(D) \le 2$ $C_4$-Proxy-Cycle JSS Regimes, and Kernel-Admitting $\Delta^- \le 2$ Strong-$P$ Beyond $K$-Partition

All claims, counterexamples, witnesses, and constructive proofs below are independently re-derived from first principles and verified in exact integer / `fractions.Fraction` arithmetic by `verify_all.py` (exit `0`). No tracked repository or Lean files were modified.

---

## 1. Target 1 — Independent Audit of Lane 234 (`thr_56febe43828f46fb880cbb68a337fc87`)

### Audit Verdict Summary

| Audited Item (Lane 234) | Verdict | Exact Verification & Key Audit Findings |
|---|---|---|
| `W12` (12v sink-free kernel-admitting $\Delta^- \le 2$, 0 $K$-partition Strong-$P$ pairs) | **AIRTIGHT** | Independently reconstructed (`Digon-W12`: 52 QKs, 132 Strong-$P$ pairs, **0** with $K \subseteq Q_1 \cup Q_2$; closed by $\{2,7,10\}, \{1,5,6\}$). Digon-free variant (`Oriented-W12`) has 27 $K$-partition pairs, confirming the digon-coupled obstruction. |
| **Theorem 2.E** (Universal $B(u)$-Absorption Lemma) | **AIRTIGHT** | Exact necessary and sufficient conditions `(C1)` and `(C2)` re-derived; verified constructively on **70/70** diverse instances (digons, non-SC, out-trees, $r \ge 2$ odd cycles). |
| **Corollary 2.E.1** (2-in-regular cycle-only $H$ with $|H| \le 17$) | **SHARP CATCH + REPAIRED** | Refuted as stated by two explicit oriented 2-in-regular sink-free witnesses: **`W21_Cor2E1`** ($n=21, |H|=12 \le 17$, $H=C_3 \sqcup C_3 \sqcup C_6$, **0/18** Thm 2.E passes) and **`W24_Cor2E1`** ($n=24, |H|=15 \le 17$, all-odd $H=C_3 \sqcup C_3 \sqcup C_9$, **0/81** Thm 2.E passes). Repaired exact thresholds: **$|H| \le 11$** (general cycle-only) and **$|H| \le 14$** (all-odd-cycle), verified on **40/40** exact instances. |
| **Theorem 2.F** (Double-Anchor $C_1$-Cover) | **AIRTIGHT** | Verified constructively on **30/30** infinite-family instances generalizing `Digon-W12` ($L_2 \in \{3, 5, 7\}$). |
| **Theorem 3.4** (Universal $\alpha(G) \le 2$ Half-Coverage Lemma) | **AIRTIGHT** | Self-contained 6-line proof via semicompleteness of $N_0(u)$; verified on **60/60** exact `Fraction` instances (including $\vec{C}_5$, digons, sinks, disconnected). |
| **Theorem 3.5** (Augmented Blocking-King Coverage & $z_0/z_1$ Dichotomy) | **AIRTIGHT** | Re-derived for both $z_0 \neq z_1$ ($y = z_1$) and $z_0 = z_1$ ($y \in N^-(z_0)$); verified on **105/105** strict graphs. |
| **Theorem 3.6** ($M$-safe closures for $M = \{z_0\}$, Regimes (a)–(d)) | **AIRTIGHT** | Verified on **80/80** strict exact `Fraction` lifts (40 zero-$m$ + 40 heavy-$M$ at $m(z_0) = 10^6$). |

---

### 1.1 Exact Re-derivation of `Digon-W12`, Theorem 2.E, Sharp Catch on Corollary 2.E.1, and Theorem 2.F

- **Witness `Digon-W12` ($n = 12$):** $H = C_1 \sqcup C_2$ with $C_1 = (0 \to 1 \to 2 \to 0)$, $C_2 = (3 \to 4 \to 5 \to 3)$, $K = \{6,7,8,9,10,11\}$. Digons $0 \leftrightarrow 6$, $1 \leftrightarrow 7$, $2 \leftrightarrow 8$ ($d^-(6)=d^-(7)=d^-(8)=1$); $9 \to 3, 10 \to 4, 11 \to 5$ with $N^-(9)=\{0,2\}$, $N^-(10)=\{1,0\}$, $N^-(11)=\{2,1\}$. Exhaustive enumeration gives 52 QKs, 132 Strong-$P$ pairs, and **0** Strong-$P$ pairs with $K \subseteq Q_1 \cup Q_2$. Why $K$-partition fails: if $K_1 = K$, Fixed-$K$ fails because every skip $i \in C_1$ leaves $6+i$ un-2-covered; if $6+i \in K_2$, then $i$ is not 1-covered by $K_1$, so $Q_1$ must add $i$ or $i^-$, both of which have out-arcs into $\{9,10,11\} \cap K_1$. Yet $Q_1 = \{2, 7, 10\}, Q_2 = \{1, 5, 6\}$ is a valid Strong-$P$ pair.

- **Theorem 2.E (Universal $B(u)$-Absorption Lemma):** Let $D$ be a finite loopless SF digraph with $\Delta^-(D) \le 2$ and outward kernel $K$, so $H = D - K$ has $\Delta^-(H) \le 1$. Choose a skip vertex $u_i$ on each odd cycle $C_i$ of $H$ ($U = \{u_1, \dots, u_r\}$), let $I(H, u)$ be the alternating independent set on $C_i - u_i$ extended greedily down all even cycles and out-trees (including children of $U$), and let $B(u) = \{q \in K : N^-_D(q) \subseteq U\}$. Set $Q_1 = K \setminus B(u)$ and $Q_2 = I(H, u) \cup B(u)$. Then $(Q_1, Q_2)$ is a Strong-$P$ pair **if and only if**:
  - **(C1)** $N^+_D(B(u)) \cap I(H, u) = \emptyset$ (independence of $Q_2$), and
  - **(C2)** letting $S_B = \{v \in H : N^-_D(v) \cap K \subseteq B(u)\}$, every $v \in S_B$ has $N^-_H(v) \cap (H \setminus S_B) \neq \emptyset$ and every $q \in B(u)$ has $N^-_D(q) \cap (U \setminus S_B) \neq \emptyset$ (2-coverage by $Q_1$).
  *Proof:* Disjointness ($Q_1 \cap Q_2 = \emptyset$), independence of $Q_1 \subseteq K$, 1-coverage of $V$ ($K \subseteq Q_1 \cup Q_2$, $H \setminus U \subseteq N^+_H[I(H,u)]$, and $U \subseteq N^+_D(K) = N^+_D(Q_1) \cup N^+_D(B(u))$), and 2-coverage by $Q_2$ ($B(u) \subseteq Q_2$, every $q \in K \setminus B(u)$ has an in-neighbor in $H \setminus U \subseteq N^+_H[I(H,u)]$, and $H \subseteq N^{++}_H[I(H,u)]$) all hold unconditionally. Independence of $Q_2$ is equivalent to `(C1)` (since $N^-(B(u)) \subseteq U$ is disjoint from $I(H,u)$), and $N^{++}_D[Q_1] = V$ is equivalent to `(C2)`. $\blacksquare$

- **Sharp Audit Catch on Corollary 2.E.1 ($|H| \le 17$):**
  When $q \in K$ is allowed to have $d^+(q) \ge 2$, a single vertex $q \in B(u)$ can hit **every** independent set $I(C_k, u_k)$ on a third cycle $C_k$ (2 consecutive vertices on an even cycle, or 3 consecutive vertices on an odd cycle), breaking the $|H| \le 17$ pigeonhole bound:
  1. **`W21_Cor2E1`** ($n = 21$, $|H| = 12 \le 17$, oriented, 2-in-regular, sink-free): $H = C_1(0,1,2) \sqcup C_2(3,4,5) \sqcup C_3(6..11)$, $K = \{12..20\}$ with $N^-(q_{i,j}) = \{i, 3+j\}$ covering all 9 pairs of $C_1 \times C_2$. Six $K$-vertices hit $I(C_1, i) \cup I(C_2, j)$ (one each), and the remaining three hit $\{6,7\}, \{8,9\}, \{10,11\} \subset C_3$. Across all $9 \times 2 = 18$ choices of $(u_1, u_2, I(C_3))$, **0/18** pass Theorem 2.E.
  2. **`W24_Cor2E1`** ($n = 24$, $|H| = 15 \le 17$, **all-odd-cycle**, oriented, 2-in-regular, sink-free): replace $C_6$ by $C_9(6..14)$ and have the 3 remaining $K$-vertices hit $\{6,7,8\}, \{9,10,11\}, \{12,13,14\}$. Since every $I(C_9, u_3)$ misses at most 2 consecutive vertices of $C_9$, **0/81** tuples pass Theorem 2.E.
  - **Repaired Corollary 2.E.1:** For 2-in-regular sink-free cycle-only $H$, Fixed-$K$ + Theorem 2.E unconditionally succeeds whenever **$|H| \le 11$** (general cycle-only) or **$|H| \le 14$** (all-odd-cycle), because $|K| \ge 9$ leaves $\sum_{q \in K} (d^+(q) - 1) = |H| - |K| \le 2$ (resp. $\le 5$), so among the $\ge 3$ vertices of $K$ forced to point outside $C_1 \cup C_2$, at least one has $d^+(q) = 1$ (resp. $d^+(q) \le 2$), which misses $I(C_3, u_3)$ for at least one choice of $u_3$. Both `W21_Cor2E1` and `W24_Cor2E1` still satisfy Strong-$P$ via Generalized Double-Anchor Strong-$P$ (Theorem 3.B below).

---

## 2. Target 2 — Arbitrary-$K$ $|B|=4, \alpha(D) \le 2$ $C_4$-Proxy-Cycle JSS

Let $D = (V, A)$ be a finite loopless SF digraph with $\alpha(D) \le 2$, king set $K$, non-king set $B = \{0,1,2,3\}$ ($0 \to 1 \to 2 \to 3 \to 0$, non-edges $(0,2), (1,3)$), and blocking kings $z_0 \in K \setminus N^{++}_D[I_0]$, $z_1 \in K \setminus N^{++}_D[I_1]$. For $M = \{z_0\}$, $P = V \setminus \{z_0\}$, and weight $p : P \to \mathbb{Q}_{\ge 0}$ with $p(P) = 1$, every distribution $\mu$ with $\Pr[z_0 \in Q] \le \frac{1}{2}$ is $M$-safe for all $m(z_0) \ge 0$, and its maximum over $\Pr[z_0 \in Q] \le \frac{1}{2}$ equals $\max(M_{\mathrm{av}}, \frac{1}{2}(M_{\mathrm{av}} + M_{\mathrm{hit}}))$, where $M_{\mathrm{av}} = \max_{z_0 \notin Q} p(N^+[Q] \cap P)$ and $M_{\mathrm{hit}} = \max_{z_0 \in Q} p(N^+[Q] \cap P)$.

### 2.1 New Closed-Form Theorems Extending Theorem 3.6 into the Remaining Regime

Partition $K_P = K \setminus \{z_0\}$ relative to $z_0$ into $A_K = N^+(z_0) \cap K_P$, $R_0 = (N^-(z_0) \setminus N^+(z_0)) \cap K_P$, and $S_0 = N_0(z_0) \cap K_P$, and (when $z_1 \neq z_0$) relative to $z_1$ into $\{z_1\} \cup A_{z_1}$, $R_{z_1}$, and $S_{z_1}$. Let $U_B(z) = B \setminus N^+(z)$ (every $b \in U_B(z)$ is non-adjacent to $z$ since $N^-(z) \cap B = \emptyset$), and let $R_{01} = R_0 \cap R_{z_1}$ (or $R_0$ when $z_1 = z_0$).

- **Structural Coupling Lemma (Answering the $v \in (R_0 \cup S_0) \setminus N^+_D[y]$ Question):**
  For $y = z_1 \neq z_0$, every $v \in (R_0 \cup S_0) \setminus N^+_D[z_1]$ satisfies one of three exact cases:
  1. **$v \in S_{z_1}$ (non-adjacent to $z_1$):** $\{z_1, v\}$ is an independent $z_0$-avoiding QK, and $D[S_{z_1} \cup U_B(z_1)]$ is semicomplete (by $\alpha(D) \le 2$), yielding a $z_0$-avoiding QK $Q_1 = \{z_1, v_1^*\}$ covering $p(\{z_1\} \cup A_{z_1}) + p(B \setminus U_B(z_1)) + \frac{1}{2} p(U_B(z_1)) + \frac{1}{2} p(S_{z_1})$.
  2. **$v \in R_{z_1} \cap R_0 = R_{01}$ ($v \to z_1$ and $v \to z_0$):** Since $z_0 \notin N^{++}[I_0]$ and $z_1 \notin N^{++}[I_1]$, we have $N^-_D(v) \cap B = \emptyset$, so $v$ admits an augmented $z_0$-avoiding QK $Q^*_v \in \{\{v\}, \{v, b\}\}$ 1-covering **all** of $B$. Moreover, if $\{r_1, r_2\} \subseteq R_{01}$ is a non-edge, $\alpha(D) \le 2$ forces $\{r_1, r_2\}$ itself to 1-cover all of $B$.
  3. **$v \in R_{z_1} \cap S_0$ ($v \to z_1$ and $v \perp z_0$):** $\{z_0, v\}$ is a $z_0$-hitting QK, and $D[S_0 \cup U_B(z_0)]$ is semicomplete, yielding $Q_0 = \{z_0, v_0^*\}$ covering $p(A_K) + p(B \setminus U_B(z_0)) + \frac{1}{2} p(U_B(z_0)) + \frac{1}{2} p(S_0)$.

- **Pointwise $U_B$-Dominance Lemma:** For any $b \in I_0 \cap U_B(z_0)$, let $v_b \in N_0(b) \cap P$ maximize coverage of the semicomplete set $N_0(b) \cap P$. If $v_b \in K_P$, then $\{b, v_b\}$ is a $z_0$-avoiding QK covering $\ge p(b) + p(N^+(b) \cap P) + \frac{1}{2} p(N_0(b) \cap P)$. If $v_b = b + 2 \in I_0$, then every $u \in N^+(b+2) \cap N_0(b) \cap K_P$ satisfies $u \not\to z_0$ (since $z_0 \notin N^{++}[I_0]$) and $u \perp b, z_0 \perp b$, hence $z_0 \to u$ by $\alpha(D) \le 2$; thus $\{z_0, b\}$ is a $z_0$-hitting QK pointwise dominating $I_b$. Symmetrically for $b \in I_1 \cap U_B(z_1)$ via $\{z_1, b\}$. $\blacksquare$

- **Theorem 3.7 (Closed-Form $M$-Safe Regimes (e)–(i) Inside the Remaining Regime):**
  In addition to Regimes (a)–(d) of Theorem 3.6, $\Phi(\mu) \ge 0$ holds unconditionally for all $m(z_0) \ge 0$ in each of the following closed-form regimes:
  - **Regime (e) [$Q_1$ Pure-$z_0$-Avoiding, $z_1 \neq z_0$]:** $p(R_{z_1}) \le p(\{z_1\} \cup A_{z_1}) + p(B \setminus U_B(z_1)) \implies Q_1$ alone satisfies $p(N^+[Q_1] \cap P) \ge \frac{1}{2} p(P)$. (In particular, closes all instances with $R_{z_1} = \emptyset$.)
  - **Regime (f) [Dual $Q_0 + Q_1$ 50/50 Mix, $z_1 \neq z_0$]:** $p(R_0) + p(R_{z_1}) \le p(A_K) + p(\{z_1\} \cup A_{z_1}) + p(B \setminus U_B(z_0)) + p(B \setminus U_B(z_1)) \implies \frac{1}{2} Q_0 + \frac{1}{2} Q_1$ achieves $\ge \frac{1}{2} p(P)$.
  - **Regime (g) [$Q^*_{R_{01}}$ Pure-$z_0$-Avoiding, both $z_1 = z_0$ and $z_1 \neq z_0$]:** $p(B) + \frac{1}{2} p(R_{01}) \ge \frac{1}{2} p(P) \implies Q^*_{R_{01}}$ (applying Thm 3.4 to $D[R_{01}]$ and augmenting singletons to $Q^*_r$) achieves $\ge \frac{1}{2} p(P)$ alone.
  - **Regime (h) [$\nu_{K_P}$ Positive-Balance]:** $e(K_P \to B) \ge e(B \xrightarrow{\text{strict}} K_P) \implies \nu_{K_P}$ (100% $z_0$-avoiding) achieves $\ge \frac{1}{2} p(P)$ alone.
  - **Regime (i) [Generalized $Q_0 + \nu_{K_P}$ 50/50 Mix (dropping $z_0 \to B$ from Regime (c))]:** $p(A_K) + \frac{2 G(K_P, B)}{p(K_P)} \ge p(R_0) + p(U_B(z_0)) \implies \frac{1}{2} Q_0 + \frac{1}{2} \nu_{K_P}$ achieves $\ge \frac{1}{2} p(P)$, where $G(K_P, B) = e(K_P \to B) + \frac{1}{2} e(K_P \perp B)$.

### 2.2 Extremal Witnesses & Honest Scope Boundary

- **`W9_L234_AK` & `W9_L234_S0`** ($n = 9$): Pure $z_0$-avoiding QKs drop to $4/10 < 1/2$, while $\frac{1}{2} Q_{\mathrm{av}} + \frac{1}{2} Q_{\mathrm{hit}}$ gives $\Phi = +4$ (resp. $+2$) for all $m(z_0) \ge 0$.
- **`W13_PaleyS0`** ($n = 13$, $z_0 = z_1 = 4$, $S_0 = T_7$ Paley tournament with $B \to S_0$): Pure $z_0$-avoiding QKs drop to **$4/11$** (and to $1/3$ as $T_m \to \infty$), while the 50/50 $M$-safe mix achieves **$13/22 > 1/2$** ($\Phi = +2$ for all $m(z_0) \ge 0$). Replacing $T_7$ by a regular tournament $T_m$ ($m \to \infty$) with weight $b \in (0, 1/2)$ on $B$ and $1 - b$ on $S_0$ gives $M_{\mathrm{av}} \to \frac{1}{2}(1 - b)$ and $M_{\mathrm{hit}} \to b + \frac{1}{2}(1 - b)$, so $\frac{1}{2}(M_{\mathrm{av}} + M_{\mathrm{hit}}) \to \frac{1}{2}$ — proving the $1/2$ threshold is **asymptotically tight**.
- **Verification & Remaining Analytical Sliver:** Across **150/150** strict remaining-regime exact `Fraction` lifts (both $m = 0$ and $m(z_0) = 10^6$), our structured $M$-safe family had **0 failures** (min $\Phi/p(P) = +0.2600$). A fully unconditional closed-form proof for the narrow coupled 4-block density sliver outside Regimes (a)–(i) (where $p(R_0) > p(A_K)$, $p(R_{z_1})$ is large, $p(B) + \frac{1}{2} p(R_{01}) < \frac{1}{2}$, and $B \xrightarrow{\text{strict}} S_0 \cup A_K$) remains open in the decoupled relaxation (which dips to $0.4976$ without enforcing the $\alpha(D) \le 2$ triple constraint on $(r \perp s, r \perp b)$).

---

## 3. Target 3 — Structural Attack on Kernel-Admitting $\Delta^- \le 2$ SF Strong-$P$

### 3.1 Theorem 3.A (Exact 2-Dicoloring Characterization for $\Delta^- \le 2$ — Answering Question 3A)

**Theorem 3.A:** A finite loopless digraph $D$ with $\Delta^-(D) \le 2$ is 2-dicolorable ($\vec{\chi}(D) \le 2$) **if and only if** $D$ contains no odd bidirected cycle $C_{2k+1}^{\leftrightarrow}$ ($k \ge 1$). In particular, $K_3^{\leftrightarrow}$ is **not** the only obstruction to 2-dicoloring in kernel-admitting $\Delta^- \le 2$ SF digraphs: **every** odd bidirected cycle $C_{2k+1}^{\leftrightarrow}$ ($k \ge 1$) is sink-free, 2-in-regular, kernel-admitting, has $\vec{\chi}(C_{2k+1}^{\leftrightarrow}) = 3$, and is automatically in-closed in any $\Delta^- \le 2$ digraph.

*Proof:* Every $C_{2k+1}^{\leftrightarrow}$ has $\vec{\chi} = 3$ (any 2-coloring contains a monochromatic bidirected edge = 2-cycle) and is kernel-admitting via $Q_1 = \{0, 2, \dots, 2k-2\}$. Conversely, let $D$ be a vertex-minimal non-2-dicolorable digraph with $\Delta^-(D) \le 2$. If any vertex $v$ has $d^-(v) \le 1$ (resp. $d^+(v) \le 1$), 2-dicoloring $D - v$ leaves a color containing no in-neighbor (resp. no out-neighbor) of $v$, which extends to $D$ without creating a monochromatic directed cycle. Thus $D$ is 2-regular ($d^-(v) = d^+(v) = 2$ for all $v$). By the Brooks-type theorem for digraph dichromatic number (Mohar 2010; Harutyunyan–Mohar 2011), a connected 2-regular digraph has $\vec{\chi}(D) = 3$ iff $D \cong C_{2k+1}^{\leftrightarrow}$ for some $k \ge 1$. Since every vertex of $C_{2k+1}^{\leftrightarrow}$ already has in-degree 2 inside $C_{2k+1}^{\leftrightarrow}$, it is in-closed in $D$. $\blacksquare$

*Verification:* $C_3^{\leftrightarrow}, C_5^{\leftrightarrow}, C_7^{\leftrightarrow}, C_9^{\leftrightarrow}$ verified ($\vec{\chi} = 3$, sink-free, 2-in-regular, two disjoint kernels); **120/120** odd-bidirected-cycle-free kernel-admitting $\Delta^- \le 2$ SF digraphs (with digons) verified 2-dicolorable.

### 3.2 New Universal Strong-$P$ Theorems Beyond $K$-Partition

- **Theorem 3.B (Generalized Double-Anchor Strong-$P$ Closing `Digon-W12`, `W21_Cor2E1`, `W24_Cor2E1`):**
  When $H = D - K$ has $r \ge 2$ cycles $C_1, \dots, C_r$, placing a double-anchor pair $(a_1, a_2) \in C_1$ (and $(b_1, b_2) \in C_2$ when $N^-(K) \subseteq C_1 \times C_2$) into $(Q_1, Q_2)$ 1-covers $C_1$ (and $C_2$) and 2-covers every $q \in K$ except at most one blocked vertex $q_1^*$ for $Q_1$ and $q_2^*$ for $Q_2$, which are absorbed directly into $Q_1, Q_2$ while alternatingly covering the remaining cycles $C_3, \dots, C_r$. Verified on `Digon-W12` ($\{2,7,10\}, \{1,5,6\}$), `W21_Cor2E1` ($\{1,3,14,9,11\}, \{2,4,15,6,10\}$), `W24_Cor2E1` ($\{1,3,17,10,12,14\}, \{2,4,18,6,8,13\}$), and **30/30** infinite-family instances.

- **Theorem 3.C (Universal Strong-$P$ for Odd-Cycle-Free $H$):**
  Every finite loopless SF digraph $D$ with $\Delta^-(D) \le 2$ and outward kernel $K$ whose complement $H = D - K$ has **no odd directed cycles** (arbitrary even cycles, out-trees, digons, sinks, disconnected components) satisfies Strong-$P$ unconditionally.
  *Proof:* Since $\Delta^-(H) \le 1$ and $H$ is odd-cycle-free, every component of $H$ is an out-tree or an even unicyclic component, so $H$ admits an outward kernel $Q_2 \subseteq H$ ($N^+_H[Q_2] = H$). Then $Q_1 = K$ and $Q_2$ are disjoint, independent, satisfy $N^+_D[Q_1] = V$, and every $q \in K$ has $N^-_D(q) \subseteq H = N^+_H[Q_2]$ (non-empty since $D$ is SF), so $N^{++}_D[Q_2] = V$. $\blacksquare$ (Verified on **60/60** exact instances.)

- **Theorem 3.D (Dual-Kernel $C_{2k+1}^{\leftrightarrow}$ Component Lifting):**
  Every odd bidirected cycle $C_{2k+1}^{\leftrightarrow}$ ($k \ge 1$) satisfies Strong-$P$ via **two disjoint kernels** $Q_1 = \{0, 2, \dots, 2k-2\}$ and $Q_2 = \{1, 3, \dots, 2k-1\}$ ($N^+[Q_1] = N^+[Q_2] = V(C_{2k+1}^{\leftrightarrow})$), so any disjoint-component union of $C_{2k+1}^{\leftrightarrow}$ with a Strong-$P$ digraph satisfies Strong-$P$ unconditionally. (Verified on **20/20** exact instances.)
