# SQK Lane 160 — Audit of Lane 157, Almost-2-OKP Case H1 Residual, and 3-Acyclic 2-Redundant $K_3$-Pruning

## Executive Summary & Status Classification

| Target / Claim | Status | Exact Evidence / Witness |
| --- | --- | --- |
| **Lane 157 Audit — Two-Set Lemma 2.2a+, Case H2, Thms 2.1–2.3** | **Verified airtight** | Exact proofs audited; 150/150 Two-Set checks, `D6` ($n=6$), 50/50 Thm 2.1 lifts, Thm 2.2–2.3 invariants in `verify_all.py` Suite 1. |
| **Lane 157 Audit — Case H3 `peel_H++` & Cor. $I_H = \emptyset$** | **Gap caught & diagnosed** | `peel_H++` alone is **refuted** in Case H3 Subcase 1a by `W15_caseH3_IHempty` ($n=15$, $I_H=\emptyset$: `peel_H++` $= [8,8,8,8] > 7$, `peel_Rx` $= 2$) and `W17_caseH3_sf` ($n=17$, sink-free, 0 digons: `peel_H++` $= [9,9,9,9] > 8$, `peel_Rx` $= 3$). |
| **Lane 157 Audit — Thm 3.1 ($I_H=\emptyset$ 3-OKP Case H3)** | **Main thm airtight; edge note on $d^+\le 1$** | Main hypothesis (existence of 2-disjoint-QK $N^+$-cover of $A_3$ in $D_{\mathrm{core}}$) is airtight; static `two_set_2okp` misses $a$ in $C_3 + \{a\}$ ($n=4$, $d^+(a)=1$) unless $D_{\mathrm{core}}$ is re-peeled. |
| **Almost-2-OKP Case H1b — 2-order `peel_Rx` + `peel_H++`** | **Refuted (sharp infinite family, ratio $\to 2/3$)** | `SF_ORI_H1b(k, k)` ($n = 14 + 3k$, 0 sinks, 0 digons): sharp threshold $k=7$ ($n=35$: $[18,18]>17$), $k=8$ ($n=38$: $[20,20]>19$), $k=9$ ($n=41$: $[22,22]>20$), $k=10$ ($n=44$: $[24,24]>22$); true QK $= 4$. |
| **Theorem 2.A — Even-$n$ Hereditary $N^+(s)\subseteq N^-(N^-(s))$ Closure** | **Unconditionally proved** | 5-line hereditary min-CE proof; kills `SF_ORI_H1b(2j, 2j)` for all even $n$; 40/40 constructive lifts verified in Suite 3. |
| **`peel_Rx+` ($N^-(x)\subseteq N^{++}(x)$)** | **Proved on $N^-(x)\subseteq N^{++}(x)$** | Closes `SF_ORI_H1b(k,k)` for $k\in\{7,8,9,10\}$ (both odd & even $n$) at size $5 \le \lfloor n/2 \rfloor$. |
| **Full Integral SQK for Almost-2-OKP (Case H1 residual)** | **Open** | C++17 SA (`sa_a2okp_rx_hpp.cpp`): 0 / 515,468 failures (bounded heuristic search, not proof). General Case H1 with arbitrary $I_H$ and $N^-(x) \not\subseteq N^{++}(x)$ remains open. |
| **3-Acyclic 3-perm & 6-perm 2-Redundant $K_3$-Pruning** | **Refuted (sharp infinite family, ratio $\to 1$)** | `G3_ori_sf(m)` ($n = 3m+12$, 0 sinks, 0 digons): all 6 perms (even with full inclusion-minimal pruning!) return $3m+1 > \lfloor n/2 \rfloor$ for all $m \ge 4$ (sharp at $m=4$, $n=24$: $13 > 12$; $m=10$, $n=42$: $31 > 21$); true QK $\le 3$. C++17 SA (`sa_3acyc_2red_k3.cpp`): 0 / 197,401 failures (bounded heuristic missed the structured family). |
| **Theorem 3.2 — 3-OKP Case H3 Arbitrary-$I_H$ Closure** | **Unconditionally proved** | Generalizes Lane 157 Thm 3.1 from $I_H=\emptyset$ to arbitrary $I_H$ with $\lvert N^-(a)\cap(T_1\cup T_2)\cap A_3\rvert \le 1$ (automatic when $d^-_{A_3}(a)\le 1$); $\lvert K_1\rvert+\lvert K_2\rvert \le n - \mathrm{surplus}_H - \lvert R_1\rvert - \lvert R_2\rvert \le n$; 120/120 verified in Suite 5. |

---

## 1. Independent Audit of Lane 157 (`sc_6ff1a5b50ca5f2ea1871791c0544e25eacb7146d3a6879471f337f7d85f05acd`)

### 1.1 Confirmed Airtight Results
1. **Two-Set Lemma 2.2a+**: For any 2-OKP digraph $D=(V,A)$ with acyclic partition $V = A_1 \sqcup A_2$, the construction produces disjoint independent sets $Q_1, Q_2$ such that $Q_1$ is a quasi-kernel of $D$, $Q_2$ 2-reaches $V \setminus S(D)$ (hence is a QK whenever $D$ is source-free), and $N^+[Q_1] \cup N^+[Q_2] = V$. Verified on 150 random 2-OKP digraphs (with/without digons, sinks, sources) in Suite 1a.
2. **Case H2 of `peel_H+` / `peel_H++`**: When $S_{\mathrm{iso}}(H) \cap N^-_D(x) \neq \emptyset$, picking $v \in S_{\mathrm{iso}}(H) \cap N^-_D(x)$ yields $K_i = I_H \cup Q_i \cup \{v\}$ ($i=1,2$). Independence holds since $S_{\mathrm{iso}}(H)$ has no arcs to or from $I_H \cup R_{\mathrm{sf}}(H)$; 2-reachability holds since $v \to x \to S_0$, $I_H \to P_H \to (S_{\mathrm{iso}}(H)\setminus S_0)$, and $Q_i$ 2-reaches $R_{\mathrm{sf}}(H)$. Since $|S_{\mathrm{iso}}(H)| \ge 1$ and $|P_H| \ge |I_H| + \mathrm{surplus}_H$,
   ```math
   |K_1| + |K_2| = 2|I_H| + |Q_1| + |Q_2| + 2 \le |V(D)| - \mathrm{surplus}_H - (|S_{\mathrm{iso}}(H)| - 1) \le |V(D)|.
   ```
   Verified airtight (including `D6`, $n=6$).
3. **Theorem 2.1 (Zero Multi-Layer Sinks in Minimum Counterexamples)**: In any hereditary class $\mathcal{C}$, a minimum counterexample $D$ of even order has no sinks (deleting a sink $z$ gives source-free $D-z$ of odd order $n-1$, whose QK $Q'$ lifts to $Q'$ or $Q'\cup\{z\}$ of size $\le n/2$). For odd order, $D$ has no depth-2 sink $w$ with $\emptyset \neq N^+(w) \subseteq Z(D)$: let $Z_w = \{z \in Z(D) : N^-(z) = \{w\}\}$, and set $S = \{w\} \cup Z_w$ if $Z_w \neq \emptyset$ else $S = \{w, z_0\}$ for any $z_0 \in N^+(w)$. Then $|S| \ge 2$, $D-S$ is source-free, and any QK $Q'$ of $D-S$ of size $\le \lfloor(n-|S|)/2\rfloor \le \lfloor n/2 \rfloor - 1$ lifts either directly (if $Q'$ 1-reaches $w$) or to $(Q'\setminus N^+(w))\cup\{w\}$ (valid because $N^+(w)\subseteq Z(D)$ consists solely of sinks). Verified 50/50 in Suite 1c.
4. **Theorem 2.2 ($D - S_0$ Forced-Distance-2)**: Whenever $S_0 \cap N^-_D(x) = \emptyset$, since `peel_sf(H)` ensures $N^+_H(S_0) \subseteq P_H$ and every $p \in P_H$ has an in-neighbor in $I_H \subseteq V(D)\setminus S_0$, $D - S_0$ is source-free. In a min-CE with $S_0 \neq \emptyset$, any QK $Q'$ of $D - S_0$ with $|Q'| \le \lfloor(n-|S_0|)/2\rfloor \le \lfloor n/2 \rfloor$ cannot contain $x$ or hit $N^-_D(x)$ (else $Q'$ 2-reaches $S_0 \subseteq N^+_D(x)$), so $Q'$ reaches $x$ at exact distance 2.
5. **Theorem 2.3 (Even-$n$ $|I_H| \le 1$ Closure)**: For even $n$, a min-CE $D$ is sink-free (Thm 2.1). Outside Case H2, if $S_0 \neq \emptyset$, then $N^+_D(s) \subseteq P_H$ forces $|I_H| \ge 1$. If $I_H = \{a\}$, then $N^-_D(s) = \{x\} = N^-_D(a)$ and $N^+_D(s) \subseteq P_H \subseteq N^+_D(a)$. Deleting $s$ gives source-free odd-order $D-s$; if a QK $Q'$ of $D-s$ fails to 2-reach $s$, it fails to 2-reach $a$ from outside $a$, forcing $a \in Q'$, hence $Q' \cap N^+(a) = \emptyset \implies Q' \cap N^+(s) = \emptyset$, so $Q' \cup \{s\}$ is an independent QK of $D$ of size $\le n/2$.

### 1.2 Audit Catch: Case H3 Subcase 1a Breaks `peel_H++` Alone
Lane 157 claimed `peel_H++` unconditionally seals all of Case H3 ($N^-_D(x) \subseteq R_{\mathrm{sf}}(H)$) and the corollary $I_H = \emptyset$. This holds in **Subcase 1b** (where at least one of $Q_1, Q_2$ intersects $N^-_D(x)$, so that branch avoids adding $S_0$), **but fails in Subcase 1a** when:
1. Neither $Q_1$ nor $Q_2$ intersects $N^-_D(x)$ (both reach $x$ at exact distance 2, forcing both $B_1 \cup S_0$ and $B_2 \cup S_0$ to pay $+|S_0|$),
2. $|S_0| \ge 2 + |S_{\mathrm{iso}}(H)\setminus S_0| + \mathrm{surplus}_H$, AND
3. $x$ has out-neighbors in BOTH $Q_1$ and $Q_2$ whose removal in x-swap+ leaves vertices of $R_{\mathrm{sf}}(H)$ at distance 3 from $x$ (making x-swap+ invalid!).

**Explicit Counterexamples to `peel_H++` Alone (Suite 1b):**
- **`W15_caseH3_IHempty`** ($n=15$, strictly oriented, $I_H = \emptyset$, $|S_0| = 6$, $R_{\mathrm{sf}}(H) = G_1 \sqcup G_2$ where each $G_j$ is $\{0,1,2,3\}$ with $0\to 1\to 2\to 0, 1\to 3, 2\to 3, 3\to 0$; $3,7 \to x$; $x \to 1, 6$ and $x \to S_0$):
  - `peel_H++` outputs $[8, 8, 8, 8] > 7 = \lfloor 15/2 \rfloor$ across both orders $(A_1, A_2)$ and $(A_2, A_1)$; x-swap+ is invalid on all 4 branches.
  - Note: `peel_Rx` closes `W15_caseH3_IHempty` at size $2 \le 7$.
- **`W17_caseH3_sf`** ($n=17$, sink-free, strictly oriented, Case H3: extends `W15` by adding $x \to a \to b \to 0$ and $S_0 \to b$):
  - `peel_H++` outputs $[9, 9, 9, 9] > 8 = \lfloor 17/2 \rfloor$ across all 4 branches; x-swap+ is invalid on all 4 branches.
  - Note: `peel_Rx` closes `W17_caseH3_sf` at size $3 \le 8$.

### 1.3 Audit Edge Note on Lane 157 Theorem 3.1
The main theorem statement of Lane 157 Thm 3.1 ($I_H=\emptyset$ 3-OKP Case H3 given two disjoint QKs $T_1, T_2$ of $D_{\mathrm{core}}$ with $A_3 \subseteq N^+[T_1] \cup N^+[T_2]$) is airtight (and generalized in Theorem 3.2 below). However, the parenthetical claim that $d^+_{D_{\mathrm{core}}}(a) \le 1$ automatically gives this via static `two_set_2okp` on $R_{\mathrm{sf}}(H)$ fails on $C_3 + \{a\}$ ($0\to 1\to 2\to 0$, $0\to a\to 1$): `two_set_2okp` gives $Q_1=\{1\}, Q_2=\{2\}$, and $Q_1$ misses $a$ at distance 3 (Suite 1d). A valid 2-disjoint-QK cover $(\{0\}, \{2, a\})$ still exists, but requires re-peeling $D_{\mathrm{core}}$.

---

## 2. Almost-2-OKP Case H1 Residual

### 2.1 Sharp Sink-Free Strictly Oriented Refutation of 2-Order `peel_Rx` + `peel_H++`
We construct the 2-parameter family **`SF_ORI_H1b(k, p)`** ($k, p \ge 1$) of order $n = 14 + k + 2p$:
- **Vertices**: $x, a, b, c$, $S_0 = \{s_1, \dots, s_k\}$, two directed $C_3$'s $(w_1, y_1, v_1)$ and $(w_2, y_2, v_2)$, a 4-vertex gadget $(g_0, g_1, g_2, g_3)$ with $g_0 \to g_1 \to g_2 \to g_0$ and $g_1, g_2 \to g_3 \to g_0$, plus $U_1, U_2$ of size $p$ each.
- **Arcs**: $x \to a \to b \to x$; $x \to S_0 \to b$; $b \to c \to v_1$; $x \to \{y_1, v_2, g_0, g_3\}$; $g_0 \to U_1 \to c$; $g_3 \to U_2 \to c$.
- **2-OKP partition of $H = D - x$**:
  $A_1 = \{a\} \cup S_0 \cup \{w_1, y_1, w_2, y_2, g_0, g_1\} \cup U_2 \cup \{c\}$, $A_2 = \{b, v_1, v_2, g_2, g_3\} \cup U_1$ (both acyclic).
- **Properties**: Source-free, sink-free, strictly oriented (0 digons), and in **Case H1b** ($I_H = \{a\}, P_H = \{b\}, N^-_D(x) = \{b\} \subseteq P_H$).

**Exact Performance Theorem (Verified in Suite 2):**
1. **`peel_H++` (both orders)**: $R_{\mathrm{sf}}(H)$ splits $U_1$ into one QK and $U_2$ into the other, neither $B_1$ nor $B_2$ hits $N^-_D(x) = \{b\}$, and x-swap+ is invalidated on all 4 branches by $x \to \{y_1, v_2, g_0, g_3\}$. Thus every branch adds $S_0$, yielding exact size $4 + k + p$.
2. **`peel_Rx` (both orders)**: $R_x = D - N^+[x]$ peels $b \in I_x$ ($b \to c$), isolating all $2p$ vertices of $U_1 \cup U_2 \subseteq U_x$. Since $b \in I_x \cap N^-_D(x)$, $x$ cannot be added, forcing all branches to add $U_x$, yielding exact size $4 + 2p$.
3. **Sharp threshold ($k = p$)**: $n = 14 + 3k$, both routines return $4 + 2k$ on all 4 branches. Thus $4 + 2k > \lfloor(14+3k)/2\rfloor \iff k \ge 7$, and $(4+2k)/(14+3k) \to 2/3$ as $k \to \infty$. Yet $Q_{\mathrm{small}} = \{x, c, y_2, g_2\}$ is a valid QK of size **4**.

| Instance | $n$ | $\lfloor n/2 \rfloor$ | `peel_Rx` (4 branches) | `peel_H++` (4 branches) | True QK | Ratio |
| --- | ---: | ---: | :---: | :---: | ---: | :---: |
| `SF_ORI_H1b(6, 6)` (boundary) | 32 | 16 | $[16, 16, 16, 16]$ | $[16, 16, 16, 16]$ | 4 | $1/2$ |
| `SF_ORI_H1b(7, 7)` (sharp odd) | 35 | 17 | $[18, 18, 18, 18] > 17$ | $[18, 18, 18, 18] > 17$ | 4 | $18/35$ |
| `SF_ORI_H1b(8, 8)` (sharp even) | 38 | 19 | $[20, 20, 20, 20] > 19$ | $[20, 20, 20, 20] > 19$ | 4 | $10/19$ |
| `SF_ORI_H1b(9, 9)` | 41 | 20 | $[22, 22, 22, 22] > 20$ | $[22, 22, 22, 22] > 20$ | 4 | $22/41$ |
| `SF_ORI_H1b(10, 10)` | 44 | 22 | $[24, 24, 24, 24] > 22$ | $[24, 24, 24, 24] > 22$ | 4 | $6/11$ |

### 2.2 New Unconditional Theorem 2.A (Even-$n$ Hereditary $N^+(s) \subseteq N^-(N^-(s))$ Closure)
**Theorem 2.A.** *Let $\mathcal{C}$ be any hereditary class of finite digraphs, and let $D=(V,A) \in \mathcal{C}$ be a minimum counterexample to SQK in $\mathcal{C}$ of **even** order $n$. Then $D$ contains no vertex $s \in V$ such that (i) $D - s$ is source-free, and (ii) $N^+_D(s) \subseteq N^-_D(N^-_D(s))$.*

**Proof.** Suppose such $s \in V$ exists. Since $D - s \in \mathcal{C}$ is source-free of odd order $n-1$, minimality yields a QK $Q'$ of $D-s$ with $|Q'| \le \lfloor(n-1)/2\rfloor = n/2 - 1$. If $Q'$ 2-reaches $s$ in $D$, then $Q'$ is a QK of $D$ of size $\le n/2 - 1$, a contradiction. Otherwise $Q'$ does not 2-reach $s$, so $Q' \cap N^-_D(s) = \emptyset$ and $Q' \cap N^-_D(N^-_D(s)) = \emptyset$. By (ii), $Q' \cap N^+_D(s) = \emptyset$ as well. Hence $Q = Q' \cup \{s\}$ is independent in $D$, 2-reaches all of $V(D)$, and satisfies $|Q| = |Q'| + 1 \le n/2$, contradiction. $\square$

- **Application**: In `SF_ORI_H1b(2j, 2j)`, every $s \in S_0$ has $N^-(s) = \{x\}$, $N^+(s) = \{b\} \subseteq N^-(x) = N^-(N^-(s))$, and $D-s$ is source-free (since $a \to b$), so Theorem 2.A immediately rules out `SF_ORI_H1b` for all even $n$. Verified on 40/40 random lifts in Suite 3.
- **Closure of `SF_ORI_H1b` for all $k$ (both parities) via `peel_Rx+`**: Whenever $N^-_D(x) \subseteq N^{++}_D(x)$ (as in `SF_ORI_H1b`, where $N^-_D(x) = \{b\}$ and $x \to a \to b$), deleting $\{x\} \cup N^+_D(x) \cup N^-_D(x)$ removes all of $N^-_D(x)$ while $x$ still 2-reaches every deleted vertex; iteratively deleting sources in $N^{++}_D(x)$ and peeling the remainder gives a valid QK containing $x$. On `SF_ORI_H1b(k, k)` ($k=7,8,9,10$), `peel_Rx+` returns size **5** (Suite 3).
- **Bounded SA Search**: `sa_a2okp_rx_hpp.cpp` evaluated 515,468 Almost-2-OKP digraphs with 0 failures (bounded heuristic evidence only; as `SF_ORI_H1b` shows, structured gadgets defeat `peel_Rx + peel_H++`). Full integral SQK for Almost-2-OKP Case H1 remains **open**.

---

## 3. 3-Acyclic 2-Redundant $K_3$-Pruning & Theorem 3.2

### 3.1 Sharp Refutation of 3-Perm & 6-Perm 2-Redundant $K_3$-Pruning to Ratio $\to 1$
We construct the 1-parameter $C_3$-symmetric 3-acyclic family **`G3_ori_sf(m)`** ($m \ge 1$) of order $n = 3m + 12$:
- **Vertices**: For $c \in \mathbb{Z}_3$, vertices $k_c, y_c, b_c, p_c$ plus an independent set $U_c$ of size $m$.
- **Arcs** (indices mod 3):
  $k_c \to \{y_{c+1}, b_c, p_{c+2}, k_{c+1}, y_c\}$; $y_c \to \{b_{c+1}\} \cup U_{c+1}$; $b_c \to \{p_c, k_{c+2}, k_{c+1}\}$; $U_c \to p_c$; $p_c \to k_c$.
- **3-Acyclic partition**: $A_c = \{k_c, b_c, y_{c+1}, p_{c+2}\} \cup U_c$ ($c \in \mathbb{Z}_3$). Inside $A_c$, the only arcs are $k_c \to \{b_c, y_{c+1}, p_{c+2}\}$, so each $A_c$ is a star (acyclic) with unique out-kernel $K(A_c) = \{k_c\} \cup U_c$.
- **Properties**: Source-free, sink-free, strictly oriented (0 digons).

**Exact Performance Theorem (Verified in Suite 4):**
By $C_3$-symmetry, for any of the 6 permutations $(p_1, p_2, p_3)$ with $p_3 = 0$:
1. $K_3 = K(A_0) = \{k_0\} \cup U_0$ and $R = V \setminus N^+[K_3] = \{b_1, p_1, k_2, y_2, b_2\} \cup U_1 \cup U_2$.
2. `peel_sf(R)` peels active source $b_1 \in I$ ($b_1 \to \{p_1, k_2\}$), isolating all $2m$ vertices of $U_1 \cup U_2 \subseteq U$ and leaving $R_{\mathrm{sf}} = \emptyset$.
3. In the $K_3$-pruning loop, $b_1 \to k_0$ drops $k_0$ from $C = K_3$, leaving $C = U_0$. Neither $U_1$ nor $U_2$ is 2-reached by $\{b_1\} \cup U_0$, so all of $U_1 \cup U_2$ is added to $Q$, yielding $Q_{\mathrm{full}} = \{b_1\} \cup U_0 \cup U_1 \cup U_2$ of size **$3m + 1$**.
4. **Full inclusion-minimality**: Every $u \in U_0 \cup U_1 \cup U_2$ is at distance 3 from $b_1$ and not 2-reached by any other $u' \in U_0 \cup U_1 \cup U_2$; $b_1$ is not 2-reached by $U_0 \cup U_1 \cup U_2$. Thus **no vertex of $Q_{\mathrm{full}}$ can be pruned** — even full inclusion-minimal pruning returns $3m + 1$ on all 6 permutations!
5. **Sharp threshold**: $3m+1 > \lfloor(3m+12)/2\rfloor \iff m \ge 4$, and $(3m+1)/(3m+12) \to 1$ as $m \to \infty$. Yet $\{k_0, y_2, p_1\}$ (or $\{k_0, y_2\}$) is a valid QK of size $\le 3$.

| Instance | $n$ | $\lfloor n/2 \rfloor$ | All 6 Perms ($K_3$-prune) | All 6 Perms (full min-prune) | Ratio | True QK |
| --- | ---: | ---: | :---: | :---: | :---: | ---: |
| `G3_ori_sf(4)` (sharp) | 24 | 12 | $[13]*6 > 12$ | $[13]*6 > 12$ | $13/24$ | $\le 3$ |
| `G3_ori_sf(5)` | 27 | 13 | $[16]*6 > 13$ | $[16]*6 > 13$ | $16/27$ | $\le 3$ |
| `G3_ori_sf(6)` | 30 | 15 | $[19]*6 > 15$ | $[19]*6 > 15$ | $19/30$ | $\le 3$ |
| `G3_ori_sf(8)` | 36 | 18 | $[25]*6 > 18$ | $[25]*6 > 18$ | $25/36$ | $\le 3$ |
| `G3_ori_sf(10)` | 42 | 21 | $[31]*6 > 21$ | $[31]*6 > 21$ | $31/42$ | $\le 3$ |

*(Note: `sa_3acyc_2red_k3.cpp` ran 197,401 bounded SA evaluations with 0 failures before `G3_ori_sf(m)` was constructed analytically, underscoring that zero SA failures do not constitute a proof.)*

### 3.2 New Unconditional Theorem 3.2 (3-OKP Case H3 Arbitrary-$I_H$ Closure)
**Theorem 3.2.** *Let $D = (V, A)$ be a source-free digraph (arbitrary digons and sinks) partitioned as $V = H \sqcup A_3$, and let $(I_H, P_H, S_{\mathrm{iso}}(H), R_{\mathrm{sf}}(H))$ be the `peel_sf(H)` decomposition of $H$. Set $D_{\mathrm{core}} = D[R_{\mathrm{sf}}(H) \cup A_3]$. Suppose:*
1. *(Case H3)* $N^-_D(A_3) \cap H \subseteq R_{\mathrm{sf}}(H)$;
2. *(2-Disjoint-QK $N^+$-cover)* $D_{\mathrm{core}}$ admits disjoint QKs $T_1, T_2$ with $A_3 \subseteq N^+_{D_{\mathrm{core}}}[T_1] \cup N^+_{D_{\mathrm{core}}}[T_2]$;
3. *(Single-hit on $I_H$)* Every $a \in I_H$ satisfies $|N^-_D(a) \cap (T_1 \cup T_2) \cap A_3| \le 1$ (automatic whenever $d^-_{A_3}(a) \le 1$ for all $a \in I_H$).

*Then $D$ admits two quasi-kernels $K_1, K_2$ satisfying*
```math
|K_1| + |K_2| \le |V(D)| - \mathrm{surplus}_H - |R_1| - |R_2| \le |V(D)|,
```
*and hence $\min(|K_1|, |K_2|) \le \lfloor |V(D)| / 2 \rfloor$.*

**Proof.** For $i \in \{1, 2\}$, define $R_i = I_H \cap N^+_D(T_i \cap A_3)$, $B_i' = T_i \cup (I_H \setminus R_i)$, $U_i = S_{\mathrm{iso}}(H) \setminus R^2_D(B_i')$, and $K_i = B_i' \cup U_i$.
1. **Disjointness of $R_1, R_2$**: By (3) and $T_1 \cap T_2 = \emptyset$, no $a \in I_H$ has in-neighbors in both $T_1 \cap A_3$ and $T_2 \cap A_3$, so $R_1 \cap R_2 = \emptyset$.
2. **Independence of $K_i$**: $T_i$ and $I_H \setminus R_i$ are each independent; `peel_sf(H)` forbids arcs between $I_H$ and $R_{\mathrm{sf}}(H)$; Case H3 forbids arcs from $I_H$ to $A_3$; and by definition of $R_i$, no arc goes from $T_i \cap A_3$ to $I_H \setminus R_i$. Thus $B_i'$ is independent. Moreover, $U_i \subseteq S_{\mathrm{iso}}(H)$ is independent, has no arcs to $I_H \cup R_{\mathrm{sf}}(H)$ (by `peel_sf(H)`) or to $A_3$ (by Case H3), and has no in-neighbors in $B_i'$ (else those vertices would lie in $R^1_D(B_i') \subseteq R^2_D(B_i')$, contradicting $U_i \cap R^2_D(B_i') = \emptyset$). Hence $K_i$ is independent.
3. **2-Reachability of $K_i$**: $T_i \subseteq B_i'$ 2-reaches $D_{\mathrm{core}}$; every $a \in I_H \setminus R_i$ is in $B_i'$ and every $a \in R_i$ is 1-reached by $T_i \cap A_3$; every $p \in P_H$ has an in-neighbor $a \in I_H$, so $p$ is 1-reached (if $a \notin R_i$) or 2-reached via $T_i \cap A_3 \to a \to p$ (if $a \in R_i$); every $u \in S_{\mathrm{iso}}(H)$ is either in $R^2_D(B_i')$ or in $U_i \subseteq K_i$. Thus $K_i$ is a QK of $D$.
4. **Disjointness of $U_1, U_2$**: Take any $u \in S_{\mathrm{iso}}(H)$.
   - If $u \in S_0 = S_{\mathrm{iso}}(H) \cap S(H)$, then since $D$ is source-free, $u$ has an in-neighbor $w \in A_3$. By (2), $w \in N^+[T_i]$ for some $i \in \{1, 2\}$, so $T_i \subseteq B_i'$ 2-reaches $u$ and $u \notin U_i$.
   - If $u \in S_{\mathrm{iso}}(H) \setminus S_0$, then $u$ has an in-neighbor $p \in P_H$ (by `peel_sf(H)`), which in turn has an in-neighbor $a \in I_H$. Since $R_1 \cap R_2 = \emptyset$, $a \notin R_i$ for some $i \in \{1, 2\}$, so $a \in B_i'$ 2-reaches $u$ via $a \to p \to u$ and $u \notin U_i$.
   Hence $U_1 \cap U_2 = \emptyset$.
5. **Size bound**: Using $|T_1| + |T_2| \le |D_{\mathrm{core}}|$, $|U_1| + |U_2| \le |S_{\mathrm{iso}}(H)|$, and $|I_H| \le |P_H| - \mathrm{surplus}_H$,
   ```math
   |K_1| + |K_2| = (|T_1|+|T_2|) + (2|I_H| - |R_1| - |R_2|) + (|U_1|+|U_2|) \le |D_{\mathrm{core}}| + |I_H| + |P_H| - \mathrm{surplus}_H - |R_1| - |R_2| + |S_{\mathrm{iso}}(H)| = |V(D)| - \mathrm{surplus}_H - |R_1| - |R_2|.
   ```
   $\square$

Verified across 120/120 randomized instances (digons, sinks, arbitrary $I_H, S_0, S_{\mathrm{iso}}\setminus S_0$) in Suite 5.

---

## 4. Reproducibility & Verification Commands

All checks are exact integer / `fractions.Fraction` arithmetic in `scratch/sqk-lane-seal-almost2okp-caseH1-and-k3prune/verify_all.py`:

```bash
python3 scratch/sqk-lane-seal-almost2okp-caseH1-and-k3prune/verify_all.py
```

Directory contents (zero tracked repository or Lean files modified):
- `verify_all.py` — 5 exact verification suites (exit 0).
- `REPORT.md` — full proofs, tables, and scope classification.
- `audit_lane157.py`, `probe_break_rx_hpp.py`, `probe_break_2red_k3.py` — exploratory audit/probe scripts.
- `sa_a2okp_rx_hpp.cpp`, `sa_3acyc_2red_k3.cpp` — C++17 simulated annealing scripts.
