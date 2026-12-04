# SQK Lane 153: Audit of Lane 152, Almost-2-OKP (`peel_H+` & Sharp Obstructions), and 3-Acyclic Iterative $K_3$-Peeling

All results below allow **arbitrary digons** and **arbitrary sinks** unless explicitly restricted. Every exact theorem, audit witness, and refutation family is verified with exact integer and `fractions.Fraction` arithmetic in `scratch/sqk-lane-seal-almost2okp-3acyclic/verify_all.py` (exit code `0`; zero tracked repository files modified).

---

## 1. Independent Audit of Lane 152 (`sc_3e968be7cac89ca43d21785b5be4a194ec30eec73257ae597c6a90b98a2a71ff`)

| Lane 152 Result | Verdict | Findings & Repairs |
|---|---|---|
| **Two-Set Lemma 2.2a+** | **100% Airtight** | Verified on all edge cases (empty $R$, isolated vertices, sources, digons, sinks; 255/255 in Suite 1). |
| **Almost-2-OKP Thm 1.1 (`peel_Rx`)** | **100% Airtight** (minor boundary note) | Requires $d^+_D(x) \ge 1$ for Case 1 (both miss $N^-_D(x)$) at odd $n$: when $d^+_D(x)=0$, $H$ is already source-free and $N^+_H[Q_1]\cup N^+_H[Q_2]=V(H)$ 2-reaches $x$ without adding $x$ to both. |
| **Almost-2-OKP Thm 1.2 (`peel_H` for $Y \subseteq S_H$)** | **2 Boundary Gaps Caught + Repaired (`peel_H+`)** | (1) **Case H2 gap** (`W11_caseH2`, $n=11$): when $N^-_D(x)\cap N^+_H[I_H]=\emptyset$ and $v\in S_{\mathrm{iso}}(H)\cap N^-_D(x)$ is already 2-reached by $I_H$, naive `peel_H` omits $v$, leaving $x$ at distance 3 (`rx=6>5`, naive `peel_H=None`, repaired `peel_H+=3`). (2) **Case H3 gap**: when $N^-_D(x)\subseteq R_{\mathrm{sf}}(H)$, Two-Set Lemma 2.2a+ alone does not guarantee both $Q_1^H, Q_2^H$ 1-reach $N^-_D(x)$ (e.g. $k=5$: $|Q_1|=3>2$, $|Q_2|=1$, $|V\setminus N^+[Q_2]|=2$). **Repaired 100% by `peel_H+` (Theorem 2.1 below).** |
| **3-Acyclic Thm 2.1 ($n\ge 14$, `P7_14_ori`)** | **100% Airtight** | Every single-core oriented Almost-2-Acyclic digraph with `true_case1=False` has unique 3-critical core $C$ ($|C|\ge 7$, $\delta^-(C)\ge 2$) and disjoint private-in-neighbor vertices $\{s(v): v\in C\}$, so $n\ge 2|C|\ge 14$. Sharp at `P7_14_ori` ($n=14$, oriented, SC, QK size $4\le 7$); 3-line algebraic proof of `true_case1=False`: any $A_3$ containing $i\in P_7$ leaves $7+i$ as a source of $H$ unless $7+i\in A_3$, which violates $7+i\in N^+(H)$. |
| **3-Acyclic Thm 2.2 (Iterative $K_3$-Peeling)** | **Main Thm Airtight; Half-Closure Cor Catch** | Monotone drop-add termination ($\le |K_3|+1$ steps) and QK validity are 100% airtight (0/1,800,000 invalid QKs in SA). **Corollary catch (`W7_k3_cor`, odd $n=7$)**: $|N^+_D(K_3)|\ge |K_3|-1$ only suffices when **exactly one** of $B_1, B_2$ misses $N^-_D(K_3)$ (giving $|K^{(2)}|\le |K_3|-1$). When **both** miss $N^-_D(K_3)$, $|N^+_D(K_3)|\ge |K_3|$ is required: on `W7_k3_cor` ($K_3=\{5,6\}\leftrightarrow 4$ plus $C_4$ on $\{0,1,2,3\}$), $|N^+(K_3)|=1=|K_3|-1$, both $B_1, B_2$ miss $N^-(K_3)$, and $|Q^{(1)}|=|Q^{(2)}|=4 > \lfloor 7/2\rfloor=3$. |

### Proof Audit of Two-Set Lemma 2.2a+ (12-Line Shift + OKP-Pair)
Given any 2-OKP digraph $R$ with $V(R) = A_1 \sqcup A_2$ (possibly empty, with sources, isolated vertices, digons, and sinks):
1. Shift $X = A_2 \setminus N^+_R(A_1)$ into $\tilde{A}_1 = A_1 \cup X$ (still OKP since no arc goes $A_1 \to X$) and $\tilde{A}_2 = A_2 \setminus X \subseteq N^+_R(\tilde{A}_1)$.
2. Let $U = \tilde{A}_1 \setminus N^+_R(\tilde{A}_2)$, $K_U = \mathrm{OK}(U)$, $W' = \tilde{A}_2 \setminus N^+_R(K_U)$, $K_{W'} = \mathrm{OK}(W')$, and $Q_1 = K_U \cup K_{W'}$. Then $Q_1$ is independent, $N^+_R[Q_1] \supseteq U \cup \tilde{A}_2$, and every $v\in \tilde{A}_1\setminus U \subseteq N^+_R(\tilde{A}_2)$ is 2-reached by $Q_1$.
3. Let $B_1 = \tilde{A}_1 \setminus K_U$, $Y = \tilde{A}_2 \setminus K_{W'}$, $Y_0 = Y \setminus N^+_R(B_1)$, $K_{Y_0} = \mathrm{OK}(Y_0)$, $B_1' = B_1 \setminus N^+_R(K_{Y_0})$, $K_{B_1'} = \mathrm{OK}(B_1')$, and $Q_2 = K_{Y_0} \cup K_{B_1'}$. Then $Q_2 \cap Q_1 = \emptyset$, $Q_2$ is independent, $N^+_R[Q_2] \supseteq B_1 \cup Y_0$, so $N^+_R[Q_1] \cup N^+_R[Q_2] \supseteq (K_U \cup \tilde{A}_2) \cup (\tilde{A}_1 \setminus K_U) = V(R)$. For every $v \in V(R)\setminus \mathrm{Src}(R)$: $B_1 \cup Y_0$ is 1-reached; $Y\setminus Y_0 \subseteq N^+_R(B_1)$ is 2-reached; $K_{W'} \subseteq N^+_R(\tilde{A}_1)\setminus N^+_R(K_U) \subseteq N^+_R(B_1)$ is 2-reached; and any $v\in K_U\setminus \mathrm{Src}(R)$ has an in-neighbor outside $\tilde{A}_2 \cup K_U$, hence in $B_1$, so $v$ is 2-reached. $\square$

---

## 2. Target 2: Almost-2-OKP ($D = H \sqcup \{x\}$, $H$ 2-OKP, Arbitrary Digons & Sinks)

### Proved Theorem 2.1 (Repaired & Strengthened `peel_H+` Standalone Closure)
Let $D = H \sqcup \{x\}$ be a finite loopless source-free digraph of order $n$ with $H$ 2-OKP, $S_H = \mathrm{Src}(H) \subseteq N^+_D(x)$. Run Greedy Active-Source Peeling on $H$ (peeling active sources of $S_H$ first) to obtain $H = N^+_H[I_H] \sqcup S_{\mathrm{iso}}(H) \sqcup R_{\mathrm{sf}}(H)$ with
$$n - 1 = 2|I_H| + \mathrm{surplus}_H + |S_{\mathrm{iso}}(H)| + |V(R_{\mathrm{sf}}(H))|.$$
Define **`peel_H+`** by the three exhaustive cases for $N^-_D(x)$:
- **Case H1** ($N^-_D(x) \cap N^+_H[I_H] \neq \emptyset$): $I_H$ already 2-reaches $x$. Apply Two-Set Lemma 2.2a+ to $R_{\mathrm{sf}}(H)$ to get $(Q_1^H, Q_2^H)$ and form $K_i = I_H \cup Q_i^H \cup (S_{\mathrm{iso}}(H) \setminus N^{+,2}_D[I_H \cup Q_i^H])$.
- **Case H2** ($N^-_D(x) \cap N^+_H[I_H] = \emptyset$ and $N^-_D(x) \cap S_{\mathrm{iso}}(H) \neq \emptyset$): Pick $v \in N^-_D(x) \cap S_{\mathrm{iso}}(H)$. Since $v \to x$, $\{v\}$ 1-reaches $x$ and 2-reaches all of $N^+_D(x) \supseteq S_H$, while $I_H$ already 2-reaches $S_{\mathrm{iso}}(H)\setminus S_H$. Thus $K_i = I_H \cup Q_i^H \cup \{v\}$ ($i=1,2$) are both valid QKs of $D$ with
  $$|K_1| + |K_2| \le 2|I_H| + |V(R_{\mathrm{sf}}(H))| + 2 = n + 1 - \mathrm{surplus}_H - |S_{\mathrm{iso}}(H)| \le n - \mathrm{surplus}_H \le n$$
  (since $|S_{\mathrm{iso}}(H)| \ge 1$). **Closes $D$ unconditionally.**
- **Case H3** ($N^-_D(x) \subseteq V(R_{\mathrm{sf}}(H))$): Apply `sc_d7a0369db6369e01bae8c6171aacd598bde426a7869a57cf3a84fea2635c915d` Theorem 1 (Case-1 2-OKP+1v) to the source-free digraph $D' = D[V(R_{\mathrm{sf}}(H)) \cup \{x\}]$, obtaining two disjoint QKs $Q_1^*, Q_2^{**}$ of $D'$ with $|Q_1^*| + |Q_2^{**}| \le |V(R_{\mathrm{sf}}(H))| + 1$.
  - **Subcase H3a** ($x \in Q_1^*$, symmetrically $x \in Q_2^{**}$): Replace $I_H \cap N^+_D(x)$ by $x$: let $B_1 = (I_H \setminus N^+_D(x)) \cup Q_1^*$ and $K_1^* = B_1 \cup (S_{\mathrm{iso}}(H) \setminus N^{+,2}_D[B_1])$. Then $K_1^*$ is independent (no arcs $x \to I_H\setminus N^+_D(x)$, no arcs $I_H \to x$ since $N^-_D(x)\subseteq R_{\mathrm{sf}}(H)$), 1-reaches $S_H$ via $x$ (so $S_{\mathrm{iso}}(H)\setminus N^{+,2}_D[B_1] \subseteq S_{\mathrm{iso}}(H)\setminus S_H$), and 2-reaches $V(D)$. Meanwhile $x \notin Q_2^{**}$, so $K_2^* = I_H \cup Q_2^{**} \cup (S_{\mathrm{iso}}(H)\cap S_H)$ is a valid QK of $D$. Summing:
    $$|K_1^*| + |K_2^*| \le 2|I_H| - |I_H\cap N^+_D(x)| + (|V(R_{\mathrm{sf}}(H))| + 1) + |S_{\mathrm{iso}}(H)| = n - \mathrm{surplus}_H - |I_H\cap N^+_D(x)| \le n.$$
    **Closes $D$ unconditionally.**
  - **Subcase H3b** ($x \notin Q_1^* \cup Q_2^{**}$): Both $B_1^H = I_H \cup Q_1^*$ and $B_2^H = I_H \cup Q_2^{**}$ 2-reach $x$.
- Additionally, in Cases H1 and H3b, if $B_i^H$ avoids both $N^-_D(x)$ and $N^+_D(x)$, try $B_i^H \cup \{x\}$ (`add_x`).

**Conclusion:** `peel_H+` (+ `add_x`) produces a valid QK of size $\le \lfloor n/2 \rfloor$ **unconditionally** unless ALL FOUR hold simultaneously:
1. $S_0 = S_{\mathrm{iso}}(H) \cap S_H$ satisfies $|S_0| \ge 2 + \mathbf{1}[n \text{ even}] + \mathrm{surplus}_H + |S_{\mathrm{iso}}(H) \setminus S_0|$;
2. $N^-_D(x) \cap S_{\mathrm{iso}}(H) = \emptyset$;
3. Neither $B_1^H$ nor $B_2^H$ hits $N^-_D(x)$ (and $x \notin Q_1^* \cup Q_2^{**}$);
4. Both $B_1^H$ and $B_2^H$ hit $N^+_D(x)$.

**Proof of Remaining Cases (H1 & H3b):** If at least one $B_i^H$ hits $N^-_D(x)$, it 2-reaches $S_0 \subseteq N^+_D(x)$ so adds $0$ vertices of $S_0$, giving $|K_1^*|+|K_2^*|\le 2|I_H|+|V(R_{\mathrm{sf}}(H))|+|S_0| \le n - 1 - \mathrm{surplus}_H \le n-1$. If neither hits $N^-_D(x)$ and some $B_i^H$ misses $N^+_D(x)$, then $B_i^H \cup \{x\}$ is a valid QK of size $|B_i^H|+1$, giving $(|B_1^H|+1)+(|B_2^H|+|S_0|) \le n - \mathrm{surplus}_H \le n$. Otherwise $|K_1^*|+|K_2^*| \le n - 1 - \mathrm{surplus}_H + |S_0| - |S_{\mathrm{iso}}(H)\setminus S_0|$, which exceeds $n + \mathbf{1}[n\text{ even}]$ iff (1) holds. $\square$

**Immediate Unconditional Corollaries:**
- **Corollary 2.1A (Low $|S_H|$ / Low $d^+_D(x)$):** Full Integral SQK holds unconditionally via `peel_H+` alone whenever $|S_H| \le 1 + \mathbf{1}[n \text{ even}]$ (in particular $|S_H| \le 1$ for all $n$, $|S_H| \le 2$ for even $n$, or $d^+_D(x) \le 1 + \mathbf{1}[n \text{ even}]$).
- **Corollary 2.1B (Repaired Lane 152 Theorem 1.2, $Y \subseteq S_H$):** Whenever `peel_Rx` fails ($|U| \ge d^+_D(x) + 2 + \mathbf{1}[n \text{ even}]$) and $Y = N^+_D(x)\cap N^-_D(U) \subseteq S_H$, peeling $S_H$ first yields $U \subseteq N^+_H(Y_{\mathrm{act}})$ and $|S_0| + |Y_{\mathrm{act}}| \le |S_H| \le d^+_D(x)$, so $|S_0| - \mathrm{surplus}_H \le (|S_0| + |Y_{\mathrm{act}}|) - |U| \le d^+_D(x) - |U| \le -2 - \mathbf{1}[n \text{ even}]$, contradicting (1). Thus `peel_Rx + peel_H+` closes $Y \subseteq S_H$ **100% unconditionally**. $\square$

### Proved Theorem 2.2 (Sharp Refutations on the $Y \not\subseteq S_H$ Residual)
The combined `peel_Rx + peel_H+` portfolio (even with `add_x`, both $(A_1, A_2)$ and $(A_2, A_1)$ orders, and even augmented by `peel_Dv` for all $v \in N^-_D(x)$) does **not** close 100% of Almost-2-OKP digraphs when $Y \not\subseteq S_H$:
1. **`W31_rxhp` ($n = 31$, $\lfloor n/2 \rfloor = 15$, Almost-2-Acyclic):** $R_{\mathrm{core}} = \{0\dots 5\}$, $Y = \{6, 7\} \not\subseteq S_H$, $U = \{8\dots 22\}$ (15 sinks under $Y$), $S_0 = \{23\dots 29\}$ (7 sinks under $x = 30$), $N^-_D(30) = \{2, 4\}$.
   - `peel_Rx` (fixed $(A_1, A_2)$) returns $16 > 15$;
   - `peel_H+` (+ `add_x`, **both** $(A_1, A_2)$ and $(A_2, A_1)$ orders) returns $16 > 15$;
   - `peel_Dv` at $v=4$ returns $9 \le 15$ (at $v=2$: $10 \le 15$).
   - SA around `W31_rxhp` also found 74 witnesses at $n=31$ breaking **2-order** `peel_Rx + peel_H+` simultaneously ($16 > 15$), while `peel_Dv` gave $0/360{,}000$ failures (`max_margin = -2`).
2. **`W41_all3` ($n = 41$, $\lfloor n/2 \rfloor = 20$, Almost-2-Acyclic with 1 digon):** Replace $(2,30),(4,30)$ in `W31_rxhp` with digon gadget $\{31, 32\}$ ($0,1 \to 31, 32 \to 30$, $31 \leftrightarrow 32$, so $d^+_D(31) = d^+_D(32) = 1$) and add 4 sinks to $S_0$ ($a=11$) and 4 sinks to $U$ ($b=19$).
   - `peel_Rx` (1-order): $21 > 20$;
   - `peel_H+` (2-order): $22 > 20$;
   - `peel_Dv(31)` (2-order): $22 > 20$;
   - `peel_Dv(32)` (2-order): $22 > 20$;
   - True QK $\{0, 1\} \cup S_0$ has size $13 \le 20$.

**Status of Full Almost-2-OKP:** Unconditional Full Integral SQK in the multi-layer sink residual ($Y \not\subseteq S_H$, $|S_0| \ge 2 + \mathbf{1}[n \text{ even}]$, $|U| \ge d^+_D(x) + 2 + \mathbf{1}[n \text{ even}]$) remains **OPEN**.

---

## 3. Target 3: General 3-Acyclic / 3-OKP ($\vec{\chi}(D) \le 3$, Arbitrary Digons & Sinks)

### Proved Theorem 3.1 (Sharp Refutation of 3-Permutation Iterative $K_3$-Peeling to $\frac{2}{3}n$)
Despite 0 / 300,000 failures in random/SA 3-acyclic search, 3-permutation Iterative $K_3$-Peeling **fails** Full Integral SQK ($|Q| \le \lfloor n/2 \rfloor$) with asymptotic ratio $\frac{2}{3}n > \frac{1}{2}n$ on two explicit 3-fold symmetric infinite families:
1. **Sink-free 3-colorable family $F_3^{\mathrm{sf}}(m)$ ($n = 12 + 3m$, $m \ge 5$):** For $p \in \{0,1,2\}$, vertices $x_p \in A_p$, $y_p, a_p \in A_{p+1}$, $b_p \in A_{p+2}$, and $m$ vertices $U_p \subseteq A_{p+2}$, with arcs $x_p \to y_p$, $a_p \leftrightarrow b_p$, $a_p, b_p \to x_p$, and $y_p \leftrightarrow u$ for all $u \in U_p$.
   - Each $A_p$ is an independent set (3-colorable), $D$ is source-free and sink-free.
   - For **every** cyclic permutation $p \in \{0,1,2\}$, $U_{(p+1)\bmod 3} \subseteq K_p$ (size $m$) has $|N^+_D(U_{(p+1)\bmod 3})| = 1$, while $a_p, b_p$ drop $x_p$ and expose all $m$ vertices of $U_p \subseteq W^{(1)}_p \cap W^{(2)}_p$, forcing **all 3 permutations** to return $2m + 4$.
   - At $m = 5$ ($n = 27$, $\lfloor n/2 \rfloor = 13$): all 3 permutations return **$14 > 13$**; at $m = 8$ ($n = 36$): **$20 > 18$** (ratio $5/9$, limit $2/3$); true QK $\{y_0, y_1, y_2, a_0, a_1, a_2\}$ has constant size **$6$**.
2. **Strictly oriented (0 digons), sink-free, 3-acyclic family $F_3^{\mathrm{ori,sf}}(m)$ ($n = 15 + 3m$, $m \ge 8$):** Replace each $a_p \leftrightarrow b_p$ with oriented $C_3$ ($a_p \to b_p \to c_p \to a_p$ with $a_p, b_p \in A_{p+1}$, $c_p \in A_{p+2}$, and $a_p, b_p, c_p \to x_p$) and replace $u \to y_p$ with $u \to x_p$ (oriented 3-cycles $x_p \to y_p \to u \to x_p$).
   - Strictly oriented (0 digons), source-free, sink-free, 3-acyclic.
   - All 3 cyclic permutations return **$2m + 4$**: at $m = 8$ ($n = 39$, $\lfloor n/2 \rfloor = 19$), all 3 permutations return **$20 > 19$**; at $m = 10$ ($n = 45$): **$24 > 22$** (ratio $8/15$, limit $2/3$); true QK has constant size **$6$**.

### Proved Theorem 3.2 (Exact 3-Permutation Sum Inequality)
For any 3-OKP partition $V(D) = A_1 \sqcup A_2 \sqcup A_3$ with $K_p = \mathrm{OK}(D[A_p])$ and Iterative $K_3$-Peeling outputs $Q^{(1)}_p, Q^{(2)}_p$:
$$\sum_{p=1}^3 \bigl(|Q^{(1)}_p| + |Q^{(2)}_p|\bigr) \le 3n + \sum_{p=1}^3 \Bigl(|K^{(1)}_p| + |K^{(2)}_p| - |K_p| - |N^+_D(K_p)| - \mathrm{surplus}_p + |W^{(1)}_p \cap W^{(2)}_p|\Bigr).$$
This explains why random/SA 3-acyclic search (0 / 300,000 failures) never breaks 3-permutation Iterative $K_3$-Peeling: failing all 3 permutations requires every part $A_p$ to simultaneously harbor a large low-expansion set $U_{(p+1)\bmod 3} \subseteq K_p$ (making $|K_p| > |N^+_D(K_p)|$) AND suffer double-hit drops exposing $U_p \subseteq W^{(1)}_p \cap W^{(2)}_p$ — the exact mechanism realized by $F_3^{\mathrm{sf}}(m)$ and $F_3^{\mathrm{ori,sf}}(m)$. Full unconditional 3-acyclic / 3-OKP SQK remains **OPEN**.

---

## 4. Empirical C++17 Search Summary (Strictly Separate from Proved Theorems)

| Script | Regime | Evaluations | Key Empirical Result |
|---|---|---:|---|
| `probe_almost2okp_sa.cpp` | Random Almost-2-Acyclic SA ($n=10..26$) | 480,000 | `rx_fails=0`, `both_fails=0` |
| `sa_targeted_almost2okp.cpp` | Structured sink-rich Almost-2-Acyclic SA ($n=10..30$) | 938,800 | `rx_fails=58,675`; **89 naive `peel_H` fails** (caught `W11_caseH2`, `h=999`) |
| `sa_targeted_almost2okp_v2.cpp` | Same with Case H2 `S_iso & Nmx` repair | 1,181,200 | `thm12_fails=0` (53,541 `y_sub_sh` `rx_fails`); 519 `S_H=empty` naive `peel_H` fails (`n=17`) |
| `sa_break_rx_h_thm1p.cpp` | `peel_Rx + peel_H + Thm 1'` ($S_H\neq\emptyset$, $Y\not\subseteq S_H$) | 937,600 | `rx_fails=5,452`, `rxh_sh_fails=0`, `all_fails=0` (`max_margin=0`) |
| `probe_break_rxhp_y2.cpp` | Structured $R_{\mathrm{core}}+Y+U+S_0$ ($y\ge 2$) vs `peel_Rx + peel_H+` | 200,000 | **Found `W31_rxhp`** ($n=31$: `rx=16, hp=16 > 15`, closed by `peel_Dv=9`) |
| `sa_almost2okp_portfolio.cpp` | SA from `W31_rxhp` vs 2-order `peel_Rx+peel_H+` & `peel_Dv` | 360,000 | **74 2-order `peel_Rx+peel_H+` CEs** (`16>15`); **0 `peel_Dv` CEs** (`max_margin=-2`) |
| `sa_3acyclic_k3peel.cpp` | General 3-acyclic SA ($n=12..30$, digons & sinks) | 300,000 | **0 / 1,800,000 invalid QKs**, **0 / 300,000 3-perm SQK fails** (`max_margin=-1`) |
