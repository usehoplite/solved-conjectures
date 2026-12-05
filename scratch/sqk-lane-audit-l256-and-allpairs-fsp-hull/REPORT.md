# SQK Lane 258: Independent Audit of Lane 256, Refutation of All-Pairs / Small-Only Theorem 1.2 Convex-Hull FSP, and Universal $y$-Hub Sink Bounds

**Scope & Verification:** All results below are derived from first principles and verified in exact integer and `fractions.Fraction` arithmetic in `verify_all.py` (3/3 suites PASS, exit 0; zero tracked repository or Lean files modified).

---

## Executive Summary

1. **Target 1 (CRITICAL AUDIT CATCH on Theorem 1.2 & Lane 256 Theorem 2.1):**
   - We discovered a **genuine, concrete 9-vertex strictly oriented, strongly connected, sink-free SF counterexample $D_9$** (and infinite family $D_{6+k}$ for all $k \ge 3$) to the `delete_Snew` lift construction of Theorem 1.2 (Lanes 250, 253, 256) and Lane 256's Theorem 2.1.
   - **Root cause:** Deleting $A_v \cup A_{s_1} \cup S_{\mathrm{new}}$ before NIF peeling can produce **cross-in-neighbor isolated vertices** $W_{\mathrm{cross}} \subseteq W_i$ whose in-neighbors lie in $(N^+(v) \setminus N^+(s_1)) \cup S_{\mathrm{new}}$ (hitting both sets), so $W_{\mathrm{cross}} \not\subseteq U_{s_1}$ and $W_{\mathrm{cross}} \not\subseteq S_v$. In Case 2 ($v \in Q_i$), $v$ 2-covers $W_{\mathrm{cross}}$, so they can be dropped safely; but in **Case 1** ($Q_{\mathrm{part}, i} \cap N^-(v) \neq \emptyset$, so $v \notin Q_i$), omitting $W_{\mathrm{cross}}$ **breaks 2-coverage (not a QK)**, while including $W_{\mathrm{cross}}$ **breaks $2|Q_i| \le n$** ($|Q_1| = |Q_2| = 5 > 9/2$ on $D_9$; $|Q_i| = k + 2 > (k+6)/2$ on $D_{6+k}$).
   - Exhaustive check over all $2^9 = 512$ subsets of $V(D_9)$ proves that at global $f$-minimizer $v = 0$ ($f(0) = f(2) = 0 = \min_u f(u)$, $S_0 = \{2\}$, $S_{\mathrm{both}} = \emptyset$, $S_{\mathrm{new}} = \{4\}$), the **unique** independent QK with $2 \in Q$ and $4 \notin Q$ is $\{2, 5, 6, 7, 8\}$ of size $5 > 9/2$.
   - When $W_{\mathrm{cross}} = \emptyset$ in Case 1, Theorem 2.1's size bound $\mathbb{E}|Q| \le n/2$ and 3-class obstruction decomposition (O1 $S_{\mathrm{new}}$, O2 $W_i \setminus W_{i,\mathrm{bad}}$, O3 $N^+(v) \setminus N^+(s_1)$) hold cleanly, and all audited witnesses (`C_5`, `W5_O2`, `C_6`, `P_7`, `W5_ori_min`) are independently certified in exact `Fraction` arithmetic.
   - For Lane 256's Target 3 theorems: **Theorem 3.1 ($H_v$-Lift Dichotomy)**, **Theorem 3.2 (Subset-Deletion Monotonicity)**, and **Theorem 3.3 ($\lambda = 1$ FSP Dual)** are **100% airtight and unconditional** for any odd-order minimal SQK counterexample with $S_{\mathrm{init}}^D(v) \subseteq Z$ (while Near-Minimizer Propagation is conditional on repairing the Case 1 $W_{\mathrm{cross}}$ gap in Theorem 1.2).

2. **Target 2 (UNCONDITIONAL REFUTATION of BOTH (H1) Small-Only & (H2) All-Pairs Theorem 1.2 Convex-Hull FSP):**
   - We **unconditionally refute both (H1) Small-Only Hull and (H2) All-Pairs Hull** of $\{\mu_{v, s_1}\}$ for **both `delete_Snew` and `keep_Snew` (Pure Lift)** under valid exact-`Fraction` FSP residual distributions $\mu_R$ on $D[R]$, via three minimal exact-`Fraction` certified strongly connected sink-free SF witnesses:
     - **`W7_H1` ($n = 7$, SC, sink-free):** Separates (H1) from (H2) for both `delete_Snew` and `keep_Snew`: $t^*_{\mathrm{H1}} = 2/5 < 1/2$ (dual $w = (0, 2/5, 1/5, 2/5, 0, 0, 0), \lambda = 0$) vs $t^*_{\mathrm{H2}} = 25/28 \ge 1/2$.
     - **`W6_H2` ($n = 6$, SC, sink-free):** Breaks **both (H1) and (H2)** for `delete_Snew` with $t^*_{\mathrm{H1}} = t^*_{\mathrm{H2}} = 1/3 < 1/2$ (dual $w = (1/3, 2/3, 0, 0, 0, 0), \lambda = 0$; full FSP $t^* = 1$).
     - **`W7_ori_H2` ($n = 7$, STRICTLY ORIENTED, SC, sink-free):** Breaks **both (H1) and (H2)** for **both `delete_Snew` and `keep_Snew`** with **$t^*_{\mathrm{H1}} = t^*_{\mathrm{H2}} = 4/9 < 1/2$** (dual $w = (0, 1/9, 4/9, 1/9, 0, 0, 1/3), \lambda = 0$), even though every single $(v, s_1)$ lift has $\mathbb{E}|Q| = 1$!
   - **Diagnosis & Restoration:** Because `W7_ori_H2` fails at $\lambda = 0$ with all 7 lifts having size $1$, the obstruction is purely **Case 1 / O3 starvation** ($N^+(v) \setminus N^+(s_1)$ starved by an adversarial valid FSP $\mu_R$ on $R$). Full FSP holds on `W7_ori_H2` at $t^* = 2/3$, and adding **king singletons** (`{0}, {1}, {2}, {3}, {5}`) immediately restores FSP ($t^* = 1/2$).

3. **Target 3 (NEW Exact Universal $y$-Hub Sink-Covering Theorems 3.4 & 3.5):**
   - Proved **Theorem 3.4 (Exact NIF + Pure $y$-Hub Lifts)**: in any order-minimal SQK counterexample $D = H \cup Z$, every $y \in V(H)$ admits an independent QK $Q_y$ of $H$ with $y \in N^+_H[Q_y]$ and
     $$2|Q_y| \le h + 1 - d^+_H(y) + \min\Big(\max(0, |S_{\mathrm{init}}^H(y)| - 2),\; \max(0, f_H(y))\Big),$$
     forcing the exact hub sink-degree bound
     $$2|Z(y)| \le |Z| - d^+_H(y) + \min\Big(\max(0, |S_{\mathrm{init}}^H(y)| - 2),\; \max(0, f_H(y))\Big).$$
   - Proved **Theorem 3.5**: whenever $\min(|S_{\mathrm{init}}^H(y)| - 2, f_H(y)) \le 0$ for all $y \in N^+_H(v)$ (at any $v \in V(H)$ with $S_{\mathrm{init}}^D(v) \subseteq Z$), combining $|S_v| \ge d^+(v) + 2$ with Theorem 3.4 gives $d^+_H(v) + 2 \le |S_v| \le d^+_H(v) \cdot \lfloor (|Z| - 1)/2 \rfloor$, **unconditionally eliminating all $|Z| \le 4$** (raising the lower bound to $|Z| \ge 5$, and $|Z| \ge 7$ whenever $d^+_H(v) = 1$).

---

## Section 1: Target 1 Audit — The $D_9$ Counterexample to `delete_Snew` Theorem 1.2 / Theorem 2.1

### 1.1 Exact Definition of $D_9$ (and $D_{6+k}$, $k \ge 3$)
Let $V(D_{6+k}) = \{0, 1, 2, 3, 4, 5\} \cup \{w_1, \dots, w_k\}$ ($n = 6 + k$) with arcs:
- Directed 6-cycle: $0 \to 1 \to 2 \to 3 \to 4 \to 5 \to 0$;
- For each $i \in \{1, \dots, k\}$: $1 \to w_i$, $4 \to w_i$, and $w_i \to 0$.

For $k = 3$ ($D_9$, $n = 9$):
- $D_9$ is **strictly oriented** (no digons), **strongly connected**, **source-free**, and **sink-free**.
- Exact $(A_u, S_u, U_u, f(u))$ values:
  - $u = 0$: $A_0 = \{0, 1\}, S_0 = \{2\}, U_0 = \{3\}, f(0) = 0$.
  - $u = 1$: $A_1 = \{1, 2, 6, 7, 8\}, S_1 = \{3\}, U_1 = \{4\}, f(1) = 0$.
  - $u = 2$: $A_2 = \{2, 3\}, S_2 = \{4\}, U_2 = \{5\}, f(2) = 0$.
  - $u = 3$: $A_3 = \{3, 4\}, S_3 = \{5\}, U_3 = \emptyset, f(3) = 1$.
  - $u = 4$: $A_4 = \{4, 5, 6, 7, 8\}, S_4 = \{0\}, U_4 = \{1\}, f(4) = 0$.
  - $u \in \{5, 6, 7, 8\}$: $A_u = \{u, 0\}, S_u = \{1\}, U_u = \{2\}, f(u) = 0$.
- Thus $v = 0$ is a **global minimizer of $f$** ($f(0) = f(2) = 0 = \min_u f(u)$), with $S_0 = \{s_1\} = \{2\}$, $S_{\mathrm{both}} = S_0 \cap S_2 = \emptyset$, $S_{\mathrm{new}} = \{4\}$, and $U_2 = \{5\}$.

### 1.2 Proof of Failure of `delete_Snew` Theorem 1.2 & Theorem 2.1 on $D_{6+k}$
**Theorem 1.1 (Failure of `delete_Snew` Lift in Case 1).** *On $D_{6+k}$ ($k \ge 3$), at the global $f$-minimizer $v = 0$ and unique $s_1 = 2 \in S_0$, deleting $B = A_0 \cup A_2 \cup S_2 = \{0, 1, 2, 3, 4\}$ leaves $G = D - B = \{5, w_1, \dots, w_k\}$ consisting of $k + 1$ isolated vertices ($I = J = R = \emptyset$, $W = \{5, w_1, \dots, w_k\}$), where $W_{\mathrm{cross}} = \{w_1, \dots, w_k\}$ is disjoint from $U_2 = \{5\}$. Moreover, EVERY independent QK $Q$ of $D_{6+k}$ with $2 \in Q$ and $4 \notin Q$ equals $\{2, 5, w_1, \dots, w_k\}$ and has $2|Q| = 2k + 4 > 6 + k = n$.*

*Proof.* Suppose $Q$ is an independent QK of $D_{6+k}$ with $2 \in Q$ and $4 \notin Q$. Since $1 \to 2 \to 3$, independence gives $1, 3 \notin Q$. Because $N^-(5) = \{4\}$ and $N^-(4) = \{3\}$ with $3, 4 \notin Q$, vertex $5$ is not 1- or 2-covered by $Q \setminus \{5\}$, forcing $5 \in Q$. Since $5 \to 0$, independence forces $0 \notin Q$. Now for every $w_i$, $N^-(w_i) = \{1, 4\}$ with $1, 4 \notin Q$, and $N^-(1) = \{0\}, N^-(4) = \{3\}$ with $0, 3 \notin Q$; hence $w_i$ is not 1- or 2-covered by $Q \setminus \{w_i\}$, forcing $w_i \in Q$ for all $i = 1, \dots, k$. Thus $Q = \{2, 5, w_1, \dots, w_k\}$, which has $|Q| = k + 2 > (6 + k)/2$ for all $k \ge 3$. $\blacksquare$

**Audit Verdict on Lane 256 Target 1 & Theorem 2.1:**
- In Lanes 250/253/256, the proof of Theorem 1.2 assumed every $w \in W_i$ not 2-covered by $S_{\mathrm{seed}, i} \cup I_i$ satisfies $N^-(w) \subseteq S_{s_1}$ (hence $w \in U_{s_1}$). This omits vertices $w \in W_{\mathrm{cross}}$ whose in-neighbors intersect both $N^+(v) \setminus N^+(s_1)$ and $S_{\mathrm{new}} \cup S_{\mathrm{both}}$. In Case 2 ($v \in Q_i$), $v$ 2-covers $W_{\mathrm{cross}}$, so the bound holds; in Case 1 ($v \notin Q_i$), $W_{\mathrm{cross}}$ is uncovered unless added to $Q_i$, which breaks $2|Q_i| \le n$ whenever $|W_{\mathrm{cross}}| \ge 3$ (e.g., $D_9$).
- Whenever $W_{\mathrm{cross}} = \emptyset$ in Case 1, Theorem 2.1's size bound $\mathbb{E}|Q| \le n/2$ and 3-class obstruction decomposition (O1 $S_{\mathrm{new}}$, O2 $W_i \setminus W_{i,\mathrm{bad}}$, O3 $N^+(v) \setminus N^+(s_1)$) hold cleanly, and all audited witnesses (`C_5`, `W5_O2`, `C_6`, `P_7`, `W5_ori_min`) are confirmed in Suite 1 of `verify_all.py`.

---

## Section 2: Target 2 — Exact `Fraction` Refutation of (H1) Small-Only & (H2) All-Pairs Convex-Hull FSP

For a sink-free SF digraph $D$, let $\{\mu_{v, s_1}\}$ be the family of all $(v, s_1)$ lifts (with valid-QK $W_{\mathrm{bad,part}}$ in Case 1 and prob-$1/2$ $v$-addition in Subcase 2a, under a valid FSP residual distribution $\mu_R$ on each $D[R]$). We test both `delete_Snew` and `keep_Snew` (Pure Lift from $v$), and both:
- **(H1) Small-Only Hull:** convex hull of $\{\mu_{v, s_1} : \mathbb{E}_{\mu_{v, s_1}}[|Q|] \le n/2\}$.
- **(H2) All-Pairs Hull:** convex hull of all $\{\mu_{v, s_1}\}$ subject to $\mathbb{E}_\mu[|Q|] \le n/2$.

### 2.1 Witness Table (100% Certified in Exact `Fraction` Simplex in `verify_all.py` Suite 2)

| Witness | $n$ | Properties | Lift Mode | H1 $t^*$ | H2 $t^*$ | Exact Dual $(w, \lambda)$ | Full FSP $t^*$ |
| :--- | :---: | :--- | :--- | :---: | :---: | :--- | :---: |
| `W7_H1` | 7 | SC, sink-free | `delete_Snew` & `keep_Snew` | **`2/5 < 1/2`** | `25/28` | $w = (0, \tfrac{2}{5}, \tfrac{1}{5}, \tfrac{2}{5}, 0, 0, 0),\, \lambda = 0$ | $\ge 1/2$ |
| `W6_H2` | 6 | SC, sink-free | `delete_Snew` | **`1/3 < 1/2`** | **`1/3 < 1/2`** | $w = (\tfrac{1}{3}, \tfrac{2}{3}, 0, 0, 0, 0),\, \lambda = 0$ | `1` |
| `W7_ori_H2` | 7 | **Strictly oriented**, SC, sink-free | **BOTH `delete_Snew` & `keep_Snew`** | **`4/9 < 1/2`** | **`4/9 < 1/2`** | $w = (0, \tfrac{1}{9}, \tfrac{4}{9}, \tfrac{1}{9}, 0, 0, \tfrac{1}{3}),\, \lambda = 0$ | `2/3` |

### 2.2 Exact Arc Lists & Structural Diagnosis
- **`W7_H1`** ($n = 7$): `[(0,1),(0,3),(0,4),(0,5),(1,0),(1,6),(2,0),(2,5),(2,6),(3,0),(3,6),(4,0),(4,6),(5,1),(5,3),(5,4),(5,6),(6,2)]`.
  - All 6 small lifts have $\mathbb{E}|Q| \in \{1, 3/2\}$ and satisfy $w \cdot \mathrm{cov} \le 2/5 < 1/2$; the only lifts achieving $w \cdot \mathrm{cov} = 1$ are `(2, 1), (2, 3), (2, 4)`, all of which have $\mathbb{E}|Q| = 4 > 7/2$ and are excluded from (H1).
- **`W6_H2`** ($n = 6$): `[(0,1),(1,4),(2,0),(2,1),(2,5),(3,2),(3,4),(4,2),(4,3),(5,0),(5,4)]`.
  - Every lift has $\mathbb{E}|Q| \le 2 < 3$, so (H1) = (H2). Vertex `1` gets 1-coverage $0$ on 5/6 lifts and $1/2$ on `(1, 3)` (Subcase 2a), where vertex `0` gets 1-coverage $0$; hence $\max w \cdot \mathrm{cov} = 1/3 < 1/2$.
- **`W7_ori_H2`** ($n = 7$, **strictly oriented**): `[(0,2),(0,4),(0,5),(1,0),(1,5),(1,6),(2,1),(2,3),(3,0),(3,1),(3,4),(4,2),(5,3),(5,4),(5,6),(6,2)]`.
  - Every single $(v, s_1)$ lift has $\mathbb{E}|Q| = 1$ identically for both `delete_Snew` and `keep_Snew`, so the size constraint is completely inactive ($\lambda = 0$)!
  - Under exact certified valid FSP residual distributions $\mu_R$ on each $D[R]$, every $(v, s_1)$ lift satisfies $w \cdot \mathrm{cov} \le 4/9 < 1/2$ because Case 1 / Obstruction O3 ($N^+(v) \setminus N^+(s_1)$) starves vertex `2` (weight $4/9$) on `(0,3), (4,None), (6,None)` and starves vertex `6` (weight $1/3$) on `(1,None), (2,0)`.
  - **Restoration:** Full FSP holds on `W7_ori_H2` at $t^* = 2/3$, and adding **king singletons** (`{0}, {1}, {2}, {3}, {5}`) immediately restores FSP at $t^* = 1/2$. Thus any universal Sink-Free FSP proof must combine non-O3 lifts (such as direct king/in-neighborhood-deletion lifts) rather than relying solely on the convex hull of black-box $(v, s_1)$ lifts.

---

## Section 3: Target 1.2 & Target 3 — Audit of Theorems 3.1–3.3 and NEW Theorems 3.4–3.5

### 3.1 Independent Audit of Lane 256 Theorems 3.1–3.3
Let $D$ be an odd-order minimal SF counterexample to SQK with sink set $Z$ ($|Z| = z$) and sink-free SF core $H = D - Z$ ($|H| = h = n - z$).
- **Theorem 3.1 ($H_v$-Lift Dichotomy):** **100% AIRTIGHT & UNCONDITIONAL** at any $v \in V(H)$ with $S_{\mathrm{init}}^D(v) \subseteq Z$. Since $H_v = H - N^+_H[v]$ is SF, any small QK $Q'$ of $H_v$ ($2|Q'| \le h - 1 - d^+_H(v)$) satisfies either:
  - Case (a) ($Q' \cap N^-_H(v) = \emptyset$): $Q_H = Q' \cup \{v\}$ 2-covers $Z_1 \cup S_v$, forcing $|Z_2| \ge |S_v| + d^+(v) \ge 2d^+(v) + 2$ and $|Z| \ge 3d^+(v) + 4 + |Z_1| \ge 7$; or
  - Case (b) ($Q' \cap N^-_H(v) \neq \emptyset$): $Q'$ is already a QK of $H$ with $2|Q'| \le h - 1 - d^+_H(v)$ and $2|Z^{\mathrm{unc}}(Q')| \ge |Z| + d^+_H(v) + 2$.
- **Theorem 3.2 (Subset-Deletion Monotonicity):** **100% AIRTIGHT & UNCONDITIONAL** ($|Y^{\mathrm{unc}}(Q_Y)| \ge \lceil(|Y| + 1)/2\rceil$; for $|Y| = 1$, $2|Q_z| = n - 1$ and $z$ is uncovered).
- **Theorem 3.3:** The **$\lambda = 1$ FSP Dual** ($2w(N^+_H[Q]) - 2|Q| \le z - h - 1$ for all QKs $Q$ of $H$) is **100% AIRTIGHT & UNCONDITIONAL**; **Near-Minimizer Propagation** depends on Theorem 1.2's `delete_Snew` inequality and is therefore **conditional** on repairing the Case 1 $W_{\mathrm{cross}}$ gap from Section 1.

### 3.2 NEW Theorem 3.4 (Exact Universal $y$-Hub Sink-Covering Bound)
**Theorem 3.4.** *Let $D = H \cup Z$ be any order-minimal SF counterexample to SQK with sink set $Z$ and sink-free SF core $H$ ($|H| = h$). For every $y \in V(H)$, let $Z(y) = \{z \in Z : y \to z\}$. Then:*
1. *(NIF $y$-Hub Lift)* $H$ has an independent QK $Q_y$ with $y \in N^+_H[Q_y]$ and
   $$2|Q_y| \le h + 1 - d^+_H(y) + \max\big(0,\, |W_{\mathrm{unc}}(y)| - 2\big) \le h + 1 - d^+_H(y) + \max\big(0,\, |S_{\mathrm{init}}^H(y)| - 2\big),$$
   where $W_{\mathrm{unc}}(y) \subseteq S_{\mathrm{init}}^H(y)$ is the set of isolated sources in NIF peeling of $H - N^+_H[y]$ with no in-neighbor in $J$ (only added in Case 1).
2. *(Pure $y$-Hub Lift)* $H$ also has an independent QK $Q_y^{\mathrm{pure}}$ with $y \in N^+_H[Q_y^{\mathrm{pure}}]$ and $2|Q_y^{\mathrm{pure}}| \le h + 1 - d^+_H(y) + f_H(y)$ (with $W_{\mathrm{bad}} = \emptyset$ unconditionally).
3. *(Hub Sink-Degree Bound)* Consequently, every $y \in V(H)$ satisfies
   $$2|Z(y)| \le |Z| - d^+_H(y) + \min\Big(\max(0,\, |S_{\mathrm{init}}^H(y)| - 2),\; \max(0,\, f_H(y))\Big).$$

*Proof.*
1. Run NIF peeling on $H - N^+_H[y]$ to obtain $I \sqcup J \sqcup W \sqcup R$ with $|J| \ge |I|$ and $R$ source-free ($|R| < n$). Let $Q_R$ be an independent QK of $D[R]$ with $2|Q_R| \le |R|$, and set $Q_{\mathrm{part}} = I \cup Q_R$. Every $w \in W$ has $N^-_H(w) \subseteq N^+_H(y) \cup J$ (since $H$ is SF and $w \notin N^+_H[y]$).
   - In Case 2 ($Q_{\mathrm{part}} \cap N^-_H(y) = \emptyset$), $Q_y = \{y\} \cup Q_{\mathrm{part}}$ is an independent QK of $H$ (as $\{y\} \cup I$ 2-covers all of $W$) with $y \in Q_y$ and $2|Q_y| \le 2 + |I| + |J| + |R| \le h + 1 - d^+_H(y)$.
   - In Case 1 ($Q_{\mathrm{part}} \cap N^-_H(y) \neq \emptyset$), $Q_{\mathrm{part}}$ 1-covers $y$ (and 2-covers $N^+_H[y]$), and the only vertices of $W$ not 2-covered by $I$ are $W_{\mathrm{unc}}(y) = \{w \in W : N^-_H(w) \cap J = \emptyset\} \subseteq S_{\mathrm{init}}^H(y)$. Since $W_{\mathrm{unc}}(y)$ has no arcs to or from $I \cup R$, $Q_y = Q_{\mathrm{part}} \cup W_{\mathrm{unc}}(y)$ is an independent QK of $H$ with $y \in N^+_H(Q_y)$ and $2|Q_y| \le h - 1 - d^+_H(y) + |W_{\mathrm{unc}}(y)|$.
2. For the Pure $y$-Hub Lift, delete $A_y^H \cup S_{\mathrm{init}}^H(y) \cup N^+_H(S_{\mathrm{init}}^H(y))$ and NIF-peel the remainder; every isolated vertex $w \in W'$ has an in-neighbor in $(N^+_H(S_{\mathrm{init}}^H(y)) \setminus A_y^H) \cup J'$, so $W'_{\mathrm{bad}} = \emptyset$ unconditionally (even in Case 1!), yielding $2|Q_y^{\mathrm{pure}}| \le h + 1 - d^+_H(y) + f_H(y)$.
3. Extending $Q \in \{Q_y, Q_y^{\mathrm{pure}}\}$ to $D$ by adding $Z^{\mathrm{unc}}(Q) \subseteq Z \setminus Z(y)$ (since $y \in N^+_H[Q]$ 2-covers $Z(y)$) gives $h + |Z| + 1 = n + 1 \le 2|Q| + 2(|Z| - |Z(y)|)$, which rearranges to the claimed bound. $\blacksquare$

### 3.3 NEW Theorem 3.5 (Elimination of $|Z| \le 4$ and $d^+_H(v) = 1, |Z| \le 6$)
**Theorem 3.5.** *In any odd-order minimal SF counterexample $D = H \cup Z$ with a vertex $v \in V(H)$ satisfying $S_{\mathrm{init}}^D(v) \subseteq Z$, suppose every $y \in N^+_H(v)$ satisfies $\min(|S_{\mathrm{init}}^H(y)| - 2, f_H(y)) \le 0$. Then:*
$$|Z| \ge 5 \quad \text{(for all } d^+_H(v) \ge 1\text{)}, \qquad \text{and} \qquad |Z| \ge 7 \quad \text{whenever } d^+_H(v) = 1.$$

*Proof.* Let $k = d^+_H(v) \ge 1$. By the Quantitative Uncovered Bound (Lane 253), $|S_v| \ge d^+(v) + 2 \ge k + 2$. By Theorem 3.4, every $y \in N^+_H(v)$ satisfies $2|Z(y)| \le |Z| - d^+_H(y) \le |Z| - 1$, so $|Z(y)| \le \lfloor (|Z| - 1)/2 \rfloor$. Since every $s \in S_v$ has $N^-(s) \subseteq N^+_H(v)$, we have $S_v \subseteq \bigcup_{y \in N^+_H(v)} Z(y)$, hence
$$k + 2 \le |S_v| \le k \cdot \left\lfloor \frac{|Z| - 1}{2} \right\rfloor.$$
If $|Z| \le 4$, then $\lfloor (|Z| - 1)/2 \rfloor \le 1$, giving $k + 2 \le k$, contradiction. If $k = 1$ and $|Z| \le 6$, then $\lfloor (|Z| - 1)/2 \rfloor \le 2$, giving $3 \le 2$, contradiction. $\blacksquare$
