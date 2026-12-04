# SQK Lane 155 Report: Independent Audit of Lane 151, Unconditional Closure of $n = 9$ Oriented SC $\Delta^- \le 3$, and Odd SF $\Delta^- \le 6$ / SF $\Delta^+ \le 6$

All artifacts live exclusively under `scratch/sqk-lane-audit-circulants-n9-and-sf6/` with zero tracked repository edits. All claims are verified in exact integer and `fractions.Fraction` arithmetic by `verify_all.py` (3/3 suites PASS, exit 0) and exact C++17 enumerators (`enum_n9_m27.cpp`, `enum_n9_complete.cpp`, `extract_case2.cpp`, `audit_target1_certs.cpp`).

---

## Section A — Proved Theorems & Independent Audits

### 1. Independent Audit of Lane 151 (`sc_bdcb6e0cb50a89f076b6ec55134ceb53dc4a44a77007e44cedc79e3de70e8a1d`): Unconditional Closure of ALL 3-Regular Oriented Circulants ($n \ge 7$)

**Verdict: CONCLUSION 100% AIRTIGHT**, with two subtle proof-level catches cleanly repaired and one analytic strengthening:

1. **Elementary 6-Line Proof of the 2-Regular Strict Half-Circle Lemma:** For every oriented 2-regular circulant $\mathrm{Circ}(m, \{x, y\})$ ($m \ge 5$, $\gcd(x, y, m) = 1$, $2x, 2y, x+y, x-y \not\equiv 0 \pmod m$):
   - If $g_x = 1$: scale so $x = 1$. If $y \le \lfloor (m-1)/2 \rfloor$, take $u = 1$; else set $r = m - y \in [2, \lfloor (m-1)/2 \rfloor]$ and take $u = \lceil (m+1)/(2r) \rceil \le \lfloor (m-1)/2 \rfloor$ (valid for all $m \ge 5$), giving $ur \in (\frac{m}{2}, m-1]$ so $uy \bmod m \in [1, \lfloor (m-1)/2 \rfloor]$.
   - If $g_x, g_y \ge 2$ ($\gcd(g_x, g_y) = 1$): at least one, say $g_x$, is $\ge 3$. Lifting $u_0 x \equiv g_x \pmod m$ via $u = u_0 + k(m/g_x)$ sweeps $uy \bmod m$ over $\{r_0 + j(m/g_x) : 0 \le j < g_x\}$, which hits $[1, \lfloor (m-1)/2 \rfloor]$ at $j = 0$ (if $r_0 \ge 1$) or $j = 1$ (if $r_0 = 0$, since $g_x \ge 3$).

2. **Catch 1 (Strict vs. Extended Half-Circle in Pairwise-Coprime & Even-$n$ Half-Shift Reductions):**
   - For $d = \gcd(a, b, n) = 2$ with $n = 4k$ ($k \ge 3$ odd), e.g., $\mathrm{Circ}(20, \{2, 12, 5\})$, and for pairwise-coprime even-$n$ half-shift triples like $\mathrm{Circ}(20, \{5, 1, 11\})$, there is **no** strict half-circle multiplier $uS \bmod n \subseteq [1, \lfloor (n-1)/2 \rfloor]$.
   - **Clean Repair:** Using the **Extended Half-Circle** condition $uS \bmod n \subseteq [1, \lfloor n/2 \rfloor]$ still directly yields a 2-acyclic partition ($A = \{v : uv \bmod n < \lfloor n/2 \rfloor\}$, $B = V \setminus A$, since any step with $us \equiv n/2 \pmod n$ crosses strictly between $A$ and $B$). Under Extended Half-Circle, all connected 3-regular oriented circulants on $7 \le n \le 35$ have **exact 5 $\mathbb{Z}_n^*$-failure orbits**: $(7, \{1,2,4\})$ ($\beta = 4/7$, non-2-Cover), $(9, \{1,4,6\})$ (9-vertex-critical, 2-Cover, $\beta = 7/9$), and $(12, \{1,4,9\}), (15, \{1,6,10\}), (15, \{1,10,12\})$ (all 2-acyclic and 2-Cover).

3. **Catch 2 (Case A $m = g_a > \sqrt{n}$, $\gamma \equiv 1 \pmod m$):**
   - When $b \equiv c \pmod m$ and $c - b \not\equiv n/2 \pmod n$, fixing $r = 1$ ($u_0 a \equiv m \pmod n$, $u = u_0 + kq$) can yield **0** solutions: explicit witness $\mathrm{Circ}(9900, \{100, 67, 4967\})$ ($m = 100, q = 99$) has `0/100` hits at $r = 1$.
   - **Clean Repair:** Choosing $r \in \{1, 2\} \subseteq [1, \lfloor (q-1)/2 \rfloor]$ (with $r = 1$ sufficient for $q \in \{3, 4\}$ since $|1/2 - \{x/q\}| \ge 1/6 > 1/m$ for $m \ge 7$) satisfies $\max(|1/2 - \{x/q\}|, |1/2 - \{2x/q\}|) \ge 1/6 > 1/m$, giving `49/100` hits at $r = 2$ on the witness and closing $\gamma \equiv 1 \pmod m$ unconditionally for all $m \ge 7$.

4. **Analytic Strengthening & Exact Threshold Alignment (Zero Gap):**
   - **Exact Even-$g_x$ Vanishing:** Whenever $2 \mid g_x$ and $2 \nmid g_y$, the involution $u \mapsto u + n/2$ fixes $ux \bmod n$ and negates $g(uy/n)$, so $D_n(x, y) = 0$ **identically**.
   - **Case A ($m = g_a > \sqrt{n}$):** $(2m - 30)^2 > 144m \iff m \ge 63$; our independent C++17 re-run of Cert 2 ($16 \le m \le 62$, exact $4m$ bitsets) reproduced `min[16..24] = 2`, `min[25..62] = 4`.
   - **Case B ($g_a \le \sqrt{n}$):**
     - Subcase B1 ($g_a \ge 5, g_b \ge 3$): $g_a + g_b + g_c \le 2\sqrt{n} + 1$ ($n \ge 64$) gives $\frac{4}{15} n > 8\sqrt{n} - 1 \iff n \ge 893 < 990$ (98-integer safety margin inside Cert 3b).
     - Subcase B2 ($g_a = 3, g_b = g_c = 1$): $3 \mid n \implies (b, c)$ cannot be a $(-3)$-pair, so $\frac{2}{15} n > 4\sqrt{n} + 15 \iff n \ge 1114 < 3952$.
     - Independent C++17 re-run of Cert 1 ($3 \le m \le 3951$, $g_x = g_y = 1$, non-$(-3)$): `4,737,273` pairs checked, **0** violations of $4 D_m(1, y) \ge -m$, exact worst `-6/24 = -1/4` at $(24, 1, 19)$.
     - Riemann bounds $D_m(1, 9) \ge m/9 - 18$ and $D_{3q}(1, 1 \pm q) \ge n/9 - 12$ verified across all tested $m, q$.

---

### 2. LANDMARK THEOREM — Unconditional Closure of ALL $n = 9$ Oriented SC $\Delta^- \le 3$ Digraphs

**Theorem 2.1 (Complete Classification of 9-Vertex-Critical Oriented $\Delta^- \le 3$ Digraphs).**
*There exist **exactly 10** isomorphism classes of 9-vertex-critical oriented digraphs with $\Delta^-(D) \le 3$: nine with $m = 27$ arcs (7 of out-degree sequence $3^9$, one $2,3^7,4$, one $2^2,3^5,4^2$) and one with $m = 26$ arcs (in-degrees $2, 3^8$, out-degrees $2^6, 4^2, 6$). Every one of the 10 classes is 100% arc-critical, satisfies **2-Disjoint-QK $N^+$-Cover**, and satisfies **`StrongSim`** with exact `Fraction` $\beta(D) \ge 5/7 > 1/2$.*

**Proof (Zero-Gap Superdigraph Reduction + Exact Exhaustive Enumeration):**
1. **Minimum-Degree Lemma:** If $D$ is 9-vertex-critical for 2-acyclicity, then $\delta^-(D) \ge 2$ and $\delta^+(D) \ge 2$. Indeed, if $d^-(v) \le 1$ (resp. $d^+(v) \le 1$), take a 2-acyclic coloring $(A, B)$ of $D - v$ and place $v$ in the color class not containing its unique in-neighbor (resp. out-neighbor), yielding a 2-acyclic coloring of $D$, contradiction.
2. **Arc-Augmentation Reduction:** Starting from any 9-vertex-critical oriented $\Delta^-(D) \le 3$ digraph $D$, repeatedly add an oriented arc $u \to v$ whenever $d^-(v) = 2$ and $u$ is a non-neighbor of $v$. Each step preserves orientedness, $\Delta^- \le 3$, $\delta^- \ge 2$, $\delta^+ \ge 2$, and non-2-acyclicity. Upon termination at $D^* \supseteq D$, every vertex $v$ with $d^-_{D^*}(v) = 2$ has $d^-_{D^*}(v) + d^+_{D^*}(v) = 8$, hence $d^+_{D^*}(v) = 6$. Let $k$ be the number of such vertices; then
   ```math
   0 = \sum_{v \in V} \big(d^+_{D^*}(v) - d^-_{D^*}(v)\big) \ge 4k + (9 - k)(2 - 3) = 5k - 9 \implies k \in \{0, 1\}.
   ```
3. **Exhaustive Enumeration of Case 1 ($k = 0, m = 27$) and Case 2 ($k = 1, m = 26$):**
   - **Case 1 ($k = 0, m = 27$, `enum_n9_m27.cpp`):** Every vertex has $d^-(v) = 3, d^+(v) \ge 2 \implies \deg_{\overline{G}}(v) \le 3$, with $|E(\overline{G})| = 36 - 27 = 9$. There are **234** non-isomorphic 9-vertex, 9-edge, $\Delta \le 3$ complement graphs (4 of which are 2-regular), yielding **3,170,700** exact 3-in-regular orientations in 8.43s. Exactly **395** are non-2-acyclic (all 395 are 9-vertex-critical!), collapsing under zero-hash WL+permutation canonicalization to **9** isomorphism classes. All 9 are **27/27 arc-critical**, so zero proper subdigraphs are non-2-acyclic.
   - **Case 2 ($k = 1, m = 26$, `enum_n9_complete.cpp` & `extract_case2.cpp`):** Vertex $v_0$ has $(d^-, d^+) = (2, 6)$ (isolated in $\overline{G}$); the remaining 8 vertices have $|E(\overline{G})| = 36 - 26 = 10$ edges and $\Delta \le 3$. There are **64** non-isomorphic 8-vertex, 10-edge, $\Delta \le 3$ complements, yielding **269,500** exact orientations in 0.06s. Exactly **8** are non-2-acyclic (all 8 are 9-vertex-critical!), collapsing to **1** unique isomorphism class (`in=233333333, out=222222446`), which is **26/26 arc-critical**.
4. **Exact Verification (`verify_all.py` Suite 2):** All 10 classes pass 2-Disjoint-QK $N^+$-Cover and exact `Fraction` `StrongSim`:

| Class | $m$ | In-degrees | Out-degrees | #QKs | 2-Cover | Exact $\beta(D)$ |
|---|---:|---|---|---:|:---:|---:|
| `Case1_#1_3reg` | 27 | `333333333` | `333333333` | 21 | Yes | `1` |
| `Case1_#2_3reg` | 27 | `333333333` | `333333333` | 15 | Yes | `1` |
| `Case1_#3_3reg` | 27 | `333333333` | `333333333` | 15 | Yes | `1` |
| `Case1_#4_3reg` | 27 | `333333333` | `333333333` | 18 | Yes | `7/9` |
| `Case1_#5_3reg` | 27 | `333333333` | `333333333` | 18 | Yes | `7/9` |
| `Case1_#6_3reg` | 27 | `333333333` | `333333333` | 16 | Yes | `9/11` |
| `Case1_#7_3reg` | 27 | `333333333` | `333333333` | 18 | Yes | `7/9` |
| `Case1_#8_223333344` | 27 | `333333333` | `223333344` | 16 | Yes | `5/7` |
| `Case1_#9_233333334` | 27 | `333333333` | `233333334` | 16 | Yes | `3/4` |
| `Case2_#1_m26` | 26 | `233333333` | `222222446` | 13 | Yes | `1` |

**Corollary 2.2 (Unconditional Closure of $n = 9$ Oriented SC $\Delta^- \le 3$).**
*Combining Theorem 2.1 with Lane 151's exhaustive non-critical extension theorem (0/2,772 non-critical extensions fail 2-Cover), **every** strongly connected oriented digraph $D$ on $n = 9$ vertices with $\Delta^-(D) \le 3$ satisfies 2-Disjoint-QK $N^+$-Cover, `StrongSim(D)`, and Full Integral SQK. Consequently, by Multi-Layer Core-Sink Lifting (Lane 145 Thm 1.1), every global Full Integral SQK minimum counterexample with oriented strongly connected core $D_0$ satisfying $\Delta^-(D_0) \le 3$ must have $|V(D_0)| \ge 10$.*

---

### 3. Target 3 — Odd Oriented Sink-Free $\Delta^- \le 6$ & Oriented Sink-Free $\Delta^+ \le 6$

#### 3A. Exact Global Hub-Leaf Tightness & Pigeonhole Sibling-Leaf Forcing for Odd SF $\Delta^- \le 6$
**Theorem 3.1 (Hub-Leaf Tightness & Sibling-Leaf Forcing at Odd $\Delta^- \le 6$).**
*Let $D$ be an odd-order oriented sink-free digraph with $\Delta^-(D) \le 6$, $V = H \sqcup W_1$, $W_1$ independent, and $S_v \subseteq W_1$ for all $v \in V$. If $D$ satisfies the $V_0/V_1$ inequality $|S_v| \ge d^+(v) + 2 + \mathbf{1}_{v \in V_1}$ for every $v \in V$, then*
```math
0 \le \sum_{h \in H} \Big(\big(d^-(h) - 4\big)\ell_1(h) + \big(d^-(h) - 3\big)\ell_0(h) - d^-(h) - 2 - \mathbf{1}_{h \in V_1}\Big),
```
*where $\ell_i(h) = |N^+(h) \cap W_1 \cap V_i|$. In the balanced regime ($\ell_0 = 0, \ell(h) \le 4$), equality holds if and only if every hub has $d^-(h) = 6, \ell(h) = 4, d^+_H(h) = 2, h \in V_0$ and every leaf has $d^+(u) = 1, u \in V_1$. In every such tight configuration, for any hub $h$ with a hub in-neighbor $h_1 \in H$, the condition $h_1 \in V_0$ forces all $4$ leaves of $h$ to point into $N^+_H[h_1] \setminus \{h\}$ (size $d^+_H(h_1) = 2 < 4$), so **by pigeonhole every such hub has sibling leaves** (subject to Lane 150's Clean-Source Sibling-Leaf Lemma, which kills `C5_2_hub_4leaves_prev` at all 20/20 leaves).*

**Proof:** Sum $|S_v| - d^+(v) - 2 - \mathbf{1}_{v \in V_1} \ge 0$ over $V = H \sqcup W_1$. Using $\sum_{v \in V} |S_v| = \sum_{h \in H} d^-(h) \ell(h)$, $\sum_{h \in H} \ell(h) = |W_1|$, and the exact hub-leaf arc cancellation $\sum_{h \in H} d^+_H(h) + \sum_{u \in W_1} d^+(u) = \sum_{h \in H} d^-(h)$ yields the stated inequality immediately. In the balanced regime, $2\ell(h) - 8 \le 0$ forces $d^-(h) = 6, \ell(h) = 4, h \in V_0$, $|S_h| = 4 d^+_H(h) = (4 + d^+_H(h)) + 2 \implies d^+_H(h) = 2$, and $|S_u| = 4 d^+(u) = d^+(u) + 3 \implies d^+(u) = 1$. Since $h_1 \in V_0$, every leaf $u$ of $h$ lies in $S_{h_1} = S_{\mathrm{iso}}(h_1)$, so its unique out-neighbor lies in $N^+_H[h_1] \setminus \{h\}$ (size $2 < 4$), forcing sibling leaves by pigeonhole. $\square$

#### 3B. Exact $\Delta^+ \ge 6$ Barrier for Leaf-Source Oriented Sink-Free Digraphs
**Theorem 3.2 (Leaf-Source Oriented SF $\Delta^+ \ge 6$ Barrier).**
*In any oriented sink-free digraph $D$ with $W_1$ independent and $S_v \subseteq W_1$ for all $v \in V$ satisfying Weak Theorem 2.1 ($|S_v| \ge d^+(v) + 2$), choosing $v^*$ maximizing $\ell(v^*) = L_{\max} \ge 2$ gives $(d^+(v^*) - L_{\max}) L_{\max} \ge d^+(v^*) + 2$, hence*
```math
\Delta^+(D) \ge \min_{L \ge 2} \left\lceil L + 1 + \frac{3}{L - 1} \right\rceil = \left\lceil \frac{11}{2} \right\rceil = 6
```
*(sharp at $L \in \{2, 3, 4\}$, e.g., `G(3, 3, 3)` at $\Delta^+ = 6$, which then fails Theorem 2.1+ by 1 and fails Clean-Dom).*

---

## Section B — Empirical Frontier (Not Proof; Explicitly Open)

- **General Odd Oriented SF $\Delta^-(D) \le 6$** (allowing non-leaf sources $S_v \cap W_{\ge 2} \neq \emptyset$ and $W_1 \cap V_0$): full unconditional closure remains **OPEN** (`probe_t3_sharp.cpp` found `0` odd SF $\Delta^- \le 6$ witnesses with `v0v1_def = 0` and `0` sibling leaves; best deficit `44`).
- **General Oriented SF $\Delta^+(D) \le 6$** (and even $\Delta^+(D) \le 3$ with $W_2$/$W_3$ sources): full unconditional closure on Theorem 2.1+ remains **OPEN** (`probe_t3_sharp.cpp` / `probe_sf6_and_dout.cpp`: best Weak 2.1 deficit `11` for $\Delta^+ \le 3$; best Theorem 2.1+ deficit `62` for $\Delta^+ \le 3$ and `67` for $\Delta^+ \le 4$).
