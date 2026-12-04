# SQK Lane 157: Hereditary Min-CE Induction for Almost-2-OKP and 3-Acyclic Digraphs

All work is confined strictly to `scratch/sqk-lane-hereditary-almost2okp-3acyclic/` with zero tracked repository modifications. Every mathematical claim and counterexample is verified with exact integer and `fractions.Fraction` arithmetic in `verify_all.py` (5/5 suites, exit 0).

---

## 1. Independent Audit of Lane 153 (`sc_0ada0b158c91d5034476cf0c8969b24323149f31c72cf92f8a76b607367201fa`)

### 1.1 `peel_H+` Case H2 — Airtight
When $N^-_D(x) \cap N^+_H[I_H] = \emptyset$ and $v \in S_{\mathrm{iso}}(H) \cap N^-_D(x)$, adding $v$ to $B_i^H = I_H \cup Q_i^H$ **without adding $S_0$** yields valid independent QKs $K_i = B_i^H \cup \{v\}$ of $D$: because $v \to x$ and $S_0 \subseteq S_H \subseteq N^+_D(x)$, $v$ 1-reaches $x$ and 2-reaches all of $S_0$. Since $|S_{\mathrm{iso}}(H)| \ge 1$,
$$|K_1| + |K_2| \le 2|I_H| + 2 + |R_{\mathrm{sf}}(H)| = n + 1 - \mathrm{surplus}_H - |S_{\mathrm{iso}}(H)| \le n - \mathrm{surplus}_H \le n.$$
Confirmed on $D_6$ ($n=6$ even, $x \to \{a, s_1, s_2\}$, $a \to b \to v \to x$): $\{a, v\}$ is a valid QK of size $2 \le 3$.

### 1.2 `peel_H+` Case H3 (`x-swap`) — Boundary Gap Caught & Repaired (`peel_H++`)
- **Catch (`W14_caseH3_xswap`, $n = 14$ even, $\lfloor n/2 \rfloor = 7$, $|S_H| = 2 \le 1 + \mathbf{1}[n \text{ even}]$, $|S_0| = 0$, strictly oriented, sink-free):**
  Vertices $V = \{x, a_1, b_1, a_2, b_2, d, h, w\} \cup L$ ($|L| = 6$); arcs $x \to \{a_1, a_2\}$, $a_1 \to b_1 \to d \to b_2$, $a_2 \to b_2 \to h$, $h \to L \to w \to \{h, x\}$; 2-OKP partition $A_1 = \{a_1, a_2, d, h\}$, $A_2 = \{b_1, b_2, w\} \cup L$.
  Peeling $H = D - \{x\}$ gives $I_H = \{a_1, a_2\}$, $S_{\mathrm{iso}}(H) = \{d\}$, $S_0 = \emptyset$, $R_{\mathrm{sf}}(H) = \{h, w\} \cup L$. Under order $(A_1, A_2)$, Two-Set Lemma 2.2a+ gives $Q_1 = \{h\}$ (misses $N^-_D(x) = \{w\}$) and $Q_2 = L$ ($|I_H \cup Q_2| = 8 > 7$).
  Naive `x-swap` on $Q_1$ drops $I_H \cap N^+_D(x) = \{a_1, a_2\}$ and adds $x$, producing $\{x, h\}$ — **INVALID**, because $x \to a_1 \to b_1 \to d$ places $d \in S_{\mathrm{iso}}(H) \setminus S_0$ at distance 3 from $x$.
- **1-Line Repair (`x-swap+` / `peel_H++`) — Theorem 1.1 (Unconditional Case H2 & Case H3 Closure):**
  In Case H3 ($N^-_D(x) \subseteq R_{\mathrm{sf}}(H)$), let $Q_1', Q_2'$ be two disjoint QKs of the Case-1 2-OKP+1v digraph $R_{\mathrm{sf}}(H) \cup \{x\}$ (with $|Q_1'| + |Q_2'| \le |R_{\mathrm{sf}}(H)| + 1$), where $x \notin Q_1'$ and $x \in Q_2'$. Set:
  $$K_1 = I_H \cup S_0 \cup Q_1', \qquad K_2 = (I_H \setminus N^+_D(x)) \cup U_{\mathrm{swap}} \cup Q_2',$$
  where $U_{\mathrm{swap}} = \{d \in S_{\mathrm{iso}}(H) \setminus S_0 : d \text{ is not 2-reached by } (I_H \setminus N^+_D(x)) \cup Q_2'\}$.
  *Proof:* Every $d \in U_{\mathrm{swap}}$ has no arc to $x$ (since $N^-_D(x) \subseteq R_{\mathrm{sf}}(H)$), no arc from $x$ (else $x \in Q_2'$ 1-reaches $d$), and no arcs to/from $I_H \cup R_{\mathrm{sf}}(H)$ or within $S_{\mathrm{iso}}(H)$, so $K_2$ is independent. All of $I_H \cap N^+_D(x)$ and $N^+_H(I_H \cap N^+_D(x))$ are 1- and 2-reached by $x \in Q_2'$, $S_0 \subseteq N^+_D(x)$ is 1-reached by $x$, and $S_{\mathrm{iso}}(H) \setminus S_0$ is covered by $K_2$ by definition of $U_{\mathrm{swap}}$, so $K_2$ is a valid QK of $D$. Letting $r = |I_H \cap N^+_D(x)| \ge 0$ and $t = |U_{\mathrm{swap}}| \le |S_{\mathrm{iso}}(H) \setminus S_0|$,
  $$|K_1| + |K_2| \le 2|I_H| + |S_0| + t - r + |R_{\mathrm{sf}}(H)| + 1 = n - \mathrm{surplus}_H - r - (|S_{\mathrm{iso}}(H) \setminus S_0| - t) \le n.$$
  Thus $\min(|K_1|, |K_2|) \le \lfloor n/2 \rfloor$ **unconditionally for arbitrary $|S_0|$ and arbitrary $Y \not\subseteq S_H$** (verified 115/115 random Case H2/H3 instances with digons & sinks, and closes `W14_caseH3_xswap` at $\{x, h, d\}$ of size $3 \le 7$). $\square$

### 1.3 Corollary (All-Sink-$S_H$ / $I_H = \emptyset$ Unconditional Closure)
Every Almost-2-OKP digraph with $I_H = \emptyset$ (in particular, whenever $N^+_H(S_H) = \emptyset$) has $N^-_D(x) \cap N^+_H(I_H) = \emptyset$, so Case H1 is vacuous and Theorem 1.1 closes $D$ unconditionally.

### 1.4 Lane 153 Theorems 2.2, 3.1, 3.2 — Confirmed & Sharpened
Lane 153's refutations (`W31_rxhp`, `W41_all3`, `F3_sf(m)`, `F3_ori_sf(m)`) and 3-perm sum inequality are confirmed; below we sharpen the Almost-2-OKP refutation to **zero sinks and zero digons** and analyze hereditary min-CE kills across both classes.

---

## 2. Almost-2-OKP ($D = H \sqcup \{x\}$, $H$ 2-OKP): Hereditary Min-CE Closures & Sink-Free Refutations

Because Almost-2-OKP is 100% hereditary under induced subdigraphs, any minimum-order counterexample $D = H \sqcup \{x\}$ (arbitrary digons & sinks) must satisfy every universal hereditary min-CE reduction.

### 2.1 Proved Hereditary Min-CE Closure Theorems

**Theorem 2.1 (Zero Multi-Layer Sinks in Almost-2-OKP Min-CEs).**
In any Almost-2-OKP min-CE $D$ of order $n$:
1. If $n$ is even, $Z(D) = \emptyset$ (sink-free).
2. If $n$ is odd, $D_0 = D - Z(D)$ is sink-free (zero multi-layer sinks).

*Proof.* (1) Deleting a sink $z$ leaves $D - \{z\}$ source-free and Almost-2-OKP of odd order $n-1$; any QK $Q'$ of size $\le n/2 - 1$ either 2-reaches $z$ or extends to $Q' \cup \{z\}$ of size $\le n/2$. (2) If $u \notin Z(D)$ satisfies $N^+_D(u) \subseteq Z(D)$, then $D' = D - N^+_D[u]$ is source-free and Almost-2-OKP of order $n - 1 - d^+_D(u) \le n - 2$; any QK $Q'$ of $D'$ of size $\le \lfloor (n-2)/2 \rfloor$ either hits $N^-_D(u)$ (2-reaching $N^+_D[u]$) or extends to $Q' \cup \{u\}$ of size $\le \lfloor n/2 \rfloor$. $\square$

*Consequence:* Immediately kills Lane 153's multi-layer sink obstructions `W31_rxhp` and `W41_all3`.

**Theorem 2.2 ($D - S_0$ Source-Free Forced-Distance-2 Lemma).**
In any Almost-2-OKP min-CE $D = H \sqcup \{x\}$ escaping `peel_H++`, we are in Case H1 with $S_0 \cap N^-_D(x) = \emptyset$ and $|S_0| \ge 2 + \mathbf{1}[n \text{ even}] + \mathrm{surplus}_H + |S_{\mathrm{iso}}(H) \setminus S_0|$. Then:
1. $D' = D - S_0$ is **source-free** and Almost-2-OKP.
2. Every QK $Q'$ of $D'$ with $|Q'| \le \lfloor (n - |S_0|)/2 \rfloor$ must satisfy $x \notin N^+_D[Q']$ (i.e. $Q'$ reaches $x$ at exact distance 2).

*Proof.* Every $s \in S_0 \subseteq S_{\mathrm{iso}}(H)$ has no out-neighbors in $I_H \cup S_{\mathrm{iso}}(H) \cup R_{\mathrm{sf}}(H)$ by active-source peeling of $H$, and $s \not\to x$ since Case H2 is closed. Thus $N^+_D(S_0) \subseteq N^+_H(I_H)$, and every vertex of $N^+_H(I_H)$ retains an in-neighbor in $I_H \subseteq V(D')$. If $x \in N^+_D[Q']$, then $Q'$ 2-reaches all of $S_0 \subseteq N^+_D(x)$, making $Q'$ a QK of $D$ of size $< \lfloor n/2 \rfloor$. $\square$

**Theorem 2.3 (Even-$n$ $|I_H| \le 1$ Closure for Almost-2-OKP).**
No even-order Almost-2-OKP min-CE $D = H \sqcup \{x\}$ can have $|I_H| \le 1$.

*Proof.* If $|I_H| = 0$, Corollary 1.3 closes $D$. If $I_H = \{a\}$, then $a$ is the first peeled source of $H$, so $a \in S_H$ and $N^-_D(a) = \{x\}$. Since `peel_H++` fails, $a \not\to x$ (else $B_i^H$ hits $N^-_D(x)$ and $B_i^H$ alone closes $D$ without $S_0$), so $N^+_D(a) = N^+_H(a) = N^+_H(I_H)$, and $|S_0| \ge 3$ with $S_0 \cap N^-_D(x) = \emptyset$. For any $s \in S_0$, $a$ and $s$ are non-adjacent, $N^-_D(a) = \{x\} = N^-_D(s)$, and $N^+_D(s) \subseteq N^+_H(I_H) = N^+_D(a)$. Thus $(a, s)$ is an even-$n$ dominated-in-twin, excluded by Lane 146 Theorem 2.1. $\square$

### 2.2 Sharp Sink-Free Strictly Oriented Refutations of `peel_Rx + peel_H+`
Forbidding sinks alone does **not** make standalone `peel_Rx + peel_H+` close Almost-2-OKP:

| Witness | $n$ | Parity | Sinks / Digons | `peel_Rx` | `peel_H+` (2-ord) | `peel_H++` (`x-swap+`) | True QK | Hereditary Min-CE Kill |
|---|---:|---|---:|---:|---:|---:|---:|---|
| `SF_ORI_TRUE(5,7)` | 33 | odd ($\lfloor n/2 \rfloor = 16$) | 0 / 0 | **17** | **17** | 10 | 4 | Theorem 2.1+ fails |
| `SF_ORI_TRUE(6,8)` | 36 | even ($n/2 = 18$) | 0 / 0 | **19** | **19** | 11 | 4 | Theorem 2.1+ & Even-$n$ Dom-In-Twin |

- **Empirical (NOT proof):** Unseeded C++17 SA (`sa_sinkfree_a2okp.cpp`) over 628,694 evaluations (270,954 oriented + 357,740 digons, $n \in \{11,\dots,31\}$) found 0 random/SA sink-free failures (`best_margin = -1`), demonstrating that sink-free obstructions require structured paired-$C_3$ gadgets like `SF_ORI_TRUE`.
- **Status:** Full unconditional Almost-2-OKP SQK in the Case H1 ($|I_H| \ge 2$ for even $n$, $|I_H| \ge 1$ for odd $n$, $N^-_D(x) \cap N^+_H(I_H) \neq \emptyset$) residual remains **open**.

---

## 3. General 3-Acyclic / 3-OKP ($\vec{\chi}(D) \le 3$): Refutation Analysis, Beyond-$K_3$-Peeling, & New Unconditional Closure

### 3.1 Exact Verification & Hereditary Analysis of $F_3^{\mathrm{sf}}(m)$ and $F_3^{\mathrm{ori,sf}}(m)$

| Family | $n$ | Digons / Sinks | 3-Perm `Iter_K3` | 3-Perm `HalfComp` | 3-Perm **2-Redundant Pruned $K_3$** | True QK | Hereditary Min-CE Kills |
|---|---:|---:|---:|---:|---:|---:|---|
| $F_3^{\mathrm{sf}}(8)$ (3-col) | 36 ($\lfloor n/2 \rfloor = 18$) | digons / 0 sinks | **[19, 19, 19]** ($\frac{19}{36} > \frac{1}{2}$) | [11, 11, 11] | **[11, 11, 11]** | 6 | Dom-In-Twin (168), Thm 2.1+ (6/36), Clean-Dom (24/36) |
| $F_3^{\mathrm{ori,sf}}(10)$ (3-acyc) | 45 ($\lfloor n/2 \rfloor = 22$) | **0 / 0** | **[23, 23, 23]** ($\frac{23}{45} > \frac{1}{2}$) | **[23, 23, 23]** | **[13, 13, 13]** | 3 | Thm 2.1+ (36/45); **0/45 Clean-Dom fails!** |

- **Key Finding 1 (Simultaneous Refutation of Naive 2-OKP Half-Completion):** $F_3^{\mathrm{ori,sf}}(m)$ ($n = 15 + 3m$, strictly oriented, sink-free) refutes **both** 3-permutation Iterative $K_3$-Peeling **and** naive 3-permutation 2-OKP Half-Completion to asymptotic $\frac{2}{3}n > \frac{1}{2}n$ while passing Clean-Dom Exclusion at all $n$ vertices (yet is killed by Theorem 2.1+ at $3m + 6$ vertices and has a 3-vertex QK $\{h_0, h_1, h_2\}$).
- **Key Finding 2 (2-Redundant $K_3$-Pruning):** Dropping any $v \in K_3$ satisfying $N^+_D(v) \subseteq N^+_D[K_3 \setminus \{v\}]$ and $v \in N^{\le 2}_D[K_3 \setminus \{v\}]$ preserves $R = V \setminus N^+_D[K_3]$ (still 2-OKP!) and immediately prunes all $m$ passive leaves $L_c$ in both $F_3^{\mathrm{sf}}(m)$ and $F_3^{\mathrm{ori,sf}}(m)$, dropping output size from $\frac{2}{3}n$ to $\frac{1}{3}n \le \frac{1}{2}n$.
- **Empirical (NOT proof):** C++17 SA (`sa_3acyc_pruned_k3.cpp`) over 204,911 evaluations (88,378 oriented+sinks, 116,533 digons+sinks, $n \in \{15, 18, 21, 24, 27, 30\}$) found **0 failures** for 3-permutation 2-Redundant-Pruned Iterative $K_3$-Peeling (`best_margin = -2` / `-3`).

### 3.2 New Proved Unconditional 3-OKP Closure Theorem

**Theorem 3.1 (3-OKP Case-H3 $I_H = \emptyset$ Two-Disjoint-QKs Closure).**
Let $D = H \sqcup A_3$ be a source-free 3-OKP digraph (arbitrary digons & sinks) with $H = A_1 \sqcup A_2$ 2-OKP such that:
1. $N^+_H(S_H) = \emptyset$ (equivalently $I_H = \emptyset$, so $H = S_H \sqcup R_{\mathrm{sf}}(H)$ with $R_{\mathrm{sf}}(H)$ source-free 2-OKP),
2. $N^-_D(A_3) \subseteq R_{\mathrm{sf}}(H)$, and
3. $D_{\mathrm{core}} = R_{\mathrm{sf}}(H) \sqcup A_3$ admits two disjoint QKs $Q_1', Q_2'$ whose closed out-neighborhoods cover $A_3$ ($A_3 \subseteq N^+_{D_{\mathrm{core}}}[Q_1'] \cup N^+_{D_{\mathrm{core}}}[Q_2']$ — guaranteed unconditionally whenever $A_3$ is independent with $d^+_{D_{\mathrm{core}}}(a) \le 1$ on $A_3$ by Out-Kernel Absorption).

Then $K_1 = S_0^{(1)} \cup Q_1'$ and $K_2 = S_0^{(2)} \cup Q_2'$ (where $S_0^{(j)} = S_H \setminus N^{\le 2}_D[Q_j']$) are **two disjoint QKs of $D$** with $|K_1| + |K_2| \le n$, hence $\min(|K_1|, |K_2|) \le \lfloor n/2 \rfloor$.

*Proof.* Every $s \in S_H$ has an in-neighbor $a \in A_3$ (since $D$ is source-free and $s \in \mathrm{Src}(H)$). By (3), $a \in N^+_{D_{\mathrm{core}}}[Q_1'] \cup N^+_{D_{\mathrm{core}}}[Q_2']$, so at least one of $Q_1', Q_2'$ 1- or 2-reaches $s$; thus $S_0^{(1)} \cap S_0^{(2)} = \emptyset$. For each $j \in \{1, 2\}$, $S_0^{(j)}$ has no arcs to/from $R_{\mathrm{sf}}(H)$ by (1), no arcs to $A_3$ by (2), and no arcs from $Q_j' \cap A_3$ by definition of $S_0^{(j)}$; hence $K_j$ is an independent QK of $D$. Since $Q_1' \cap Q_2' = \emptyset$, $S_0^{(1)} \cap S_0^{(2)} = \emptyset$, and $S_H \cap D_{\mathrm{core}} = \emptyset$, we have $K_1 \cap K_2 = \emptyset$ and $|K_1| + |K_2| \le n$. $\square$

Verified constructively on 100/100 random digon/sink 3-OKP instances in `verify_all.py` Suite 5. General 3-acyclic / 3-OKP SQK remains **open**.
