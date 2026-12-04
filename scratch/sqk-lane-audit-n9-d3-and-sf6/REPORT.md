# SQK Lane 158 — Independent Audit of Lane 155, Oriented SC $\Delta^- \le 3$ Beyond $n = 9$, and General Odd Oriented Sink-Free $\Delta^- \le 6$

All work is confined to `scratch/sqk-lane-audit-n9-d3-and-sf6/` (zero tracked repository or Lean modifications). Every exact integer and `fractions.Fraction` claim is verified in `verify_all.py` (exit code 0), backed by three independent C++17 programs (`audit_n9_indep.cpp`, `probe_n10_d3.cpp`, `probe_n10_d3_targeted.cpp`, `probe_odd_sf_d6.cpp`).

---

## Target 1 — Independent Audit of Lane 155 (`thr_d1efbd2331484beeb1909a4ecf6f9b47`)

**Overall Verdict:** Lane 155's unconditional closure of 100% of $n = 9$ oriented SC $\Delta^- \le 3$ digraphs, its two proof-level repairs to Lane 151 (3-regular oriented circulants), and its odd SF $\Delta^- \le 6$ hub-leaf cancellation (under $V = H \sqcup W_1$, $W_1$ independent, $S_v \subseteq W_1$) are **100% airtight**. Our Target 3 analysis additionally constructs an explicit infinite sharpness family $C_{k,\mu=1}$ proving that Lane 155's $S_v \subseteq W_1$ restriction is strictly necessary for pure $V_0/V_1$ discharging.

### 1.1 Zero-Gap Superdigraph Reduction for $n = 9$ Oriented SC $\Delta^- \le 3$
Let $D$ be any $9$-vertex-critical non-$2$-acyclic oriented digraph with $\Delta^-(D) \le 3$.
1. **Minimum Degrees ($\delta^-, \delta^+ \ge 2$):** If $d^-(v) \le 1$, any $2$-acyclic coloring of $D - v$ leaves a color $a \in \{0, 1\}$ unused on $N^-(v)$; assigning $v$ color $a$ gives $v$ in-degree $0$ in its color class, extending the $2$-acyclic coloring to $D$, contradiction. Symmetrically $d^+(v) \ge 2$.
2. **Maximal Augmentation:** Greedily adding an arc $u \to v$ between any non-adjacent pair $\{u, v\}$ with $d^-(v) \le 2$ preserves orientedness, $\Delta^- \le 3$, $\delta^-, \delta^+ \ge 2$, and non-$2$-acyclicity (adding arcs cannot destroy directed cycles). At termination in a maximal superdigraph $D^*$, every vertex $v$ with $d^-(v) \le 2$ is adjacent to all $8$ other vertices, hence has $(d^-(v), d^+(v)) = (2, 6)$ (a *saturated-2* vertex).
3. **Exact Bound $k \in \{0, 1\}$:** Let $k$ be the number of saturated-2 vertices in $D^*$. Then $\sum_{v \in V} d^+(v) = \sum_{v \in V} d^-(v) = 2k + 3(9-k) = 27 - k$. Since every saturated-2 vertex has $d^+ = 6$ and every other vertex has $d^+ \ge 2$,
   $$27 - k \ge 6k + 2(9 - k) = 18 + 4k \implies 5k \le 9 \implies k \in \{0, 1\}.$$
4. **Completeness of the $234 + 64$ Complements:** For every $v \in V(D^*)$, $d_{G}(v) = d^-(v) + d^+(v) \ge 3 + 2 = 5$ (and $= 8$ for saturated-2 vertices), so the complement $\overline{G} = K_9 - E(G)$ has $\Delta(\overline{G}) \le 3$.
   - **Case 1 ($k = 0, m = 27$):** $\overline{G}$ has $9$ vertices, $36 - 27 = 9$ edges, and $\Delta \le 3$.
   - **Case 2 ($k = 1, m = 26$):** The unique saturated-2 vertex $s$ is isolated in $\overline{G}$, and $\overline{G} - s$ has $8$ vertices, $36 - 26 = 10$ edges, and $\Delta \le 3$.
   - **Subdigraph Recovery:** Since every non-$2$-acyclic superdigraph $D^*$ found in Cases 1 and 2 turns out to be **100% arc-critical** ($27/27$ and $26/26$), none has a proper non-$2$-acyclic spanning subdigraph, so $D = D^*$ identically.

### 1.2 Independent Zero-Hash Exhaustive Enumeration (`audit_n9_indep.cpp`, 23.2s) & Exact `Fraction` Verification
Our completely independent C++17 enumerator reproduced Lane 155's counts to the single digit:
- **Case 1 ($k = 0, m = 27$):** `234` non-isomorphic complements $\to$ `3,170,700` exact orientations $\to$ `395` non-$2$-acyclic (`395/395` $9$-vertex-critical) $\to$ **9** isomorphism classes, all `27/27` arc-critical.
- **Case 2 ($k = 1, m = 26$):** `64` non-isomorphic complements $\to$ `269,500` exact orientations $\to$ `8` non-$2$-acyclic (`8/8` $9$-vertex-critical) $\to$ **1** isomorphism class (`in=233333333, out=222222446`), `26/26` arc-critical.

Independent exact `Fraction` primal/dual simplex in `verify_all.py` (Suite 1) verified all **10/10** classes:

| Class | $m$ | Arc-Crit | $\lvert\mathcal{Q}\rvert$ | 2-Disj-QK $N^+$-Cover Pairs | Exact `StrongSim` $\beta(D)$ |
| --- | --- | --- | --- | --- | --- |
| `C1_0` | 27 | 27/27 | 21 | 66 | `1` |
| `C1_1` | 27 | 27/27 | 15 | 48 | `1` |
| `C1_2` | 27 | 27/27 | 15 | 41 | `1` |
| `C1_3` | 27 | 27/27 | 18 | 36 | `7/9` |
| `C1_4` | 27 | 27/27 | 18 | 33 | `7/9` |
| `C1_5` | 27 | 27/27 | 16 | 37 | `9/11` |
| `C1_6` | 27 | 27/27 | 18 | 33 | `7/9` |
| `C1_7` | 27 | 27/27 | 16 | 30 | `3/4` |
| `C1_8` | 27 | 27/27 | 16 | 25 | **`5/7`** |
| `C2_0` | 26 | 26/26 | 13 | 20 | `1` |

Thus $\min \beta(D) = 5/7 > 1/2$, confirming unconditional closure of 100% of $n = 9$ oriented SC $\Delta^- \le 3$ digraphs (and $|V(D_0)| \ge 10$ for any oriented SC $\Delta^- \le 3$ SQK minimum counterexample core).

### 1.3 Audit of Lane 151 Proof Repairs (in Lane 155)
Verified independently in `verify_all.py` (Suite 1):
- **Extended Half-Circle:** On $\mathrm{Circ}(20, \{2, 12, 5\})$ and $\mathrm{Circ}(20, \{5, 1, 11\})$, there are `0` strict half-circle multipliers in $[1, \lfloor (n-1)/2 \rfloor]$, while extended half-circle multipliers in $[1, \lfloor n/2 \rfloor]$ exist and directly partition $\mathbb{Z}_n$ into $[0, n/2 - 1]$ and $[n/2, n-1]$, each strictly increasing along every arc (acyclic).
- **Case A $r \in \{1, 2\}$ Repair:** On $\mathrm{Circ}(9900, \{100, 67, 4967\})$, $r = 1$ yields `0/100` hits while $r = 2$ yields `49/100` hits.
- **Even-$g_x$ Vanishing:** $D_n(x, y) = 0$ identically whenever $2 \mid \gcd(x, n)$ and $2 \nmid \gcd(y, n)$ (confirmed across $n \in \{12, 18, 24, 30, 36\}$).

---

## Target 2 — Oriented SC $\Delta^- \le 3$ Beyond $n = 9$ (Structural Theorems & $n = 10$ Probe)

### 2.1 Theorem 2.1 (Universal 3-Acyclicity of ALL Oriented $\Delta^- \le 3$ Digraphs — Arbitrary $\Delta^+$, Arbitrary $n$)
**Theorem 2.1.** *Every finite oriented digraph $D$ with $\Delta^-(D) \le 3$ (and arbitrary $\Delta^+(D)$) satisfies $\vec{\chi}(D) \le 3$.*

**Proof.** Suppose for contradiction $\vec{\chi}(D) \ge 4$, and let $H \subseteq D$ be a minimum-order induced subdigraph with $\vec{\chi}(H) = 4$. Then $H$ is connected and $4$-vertex-critical, which forces $\delta^-(H) \ge 3$ and $\delta^+(H) \ge 3$ (if $d^-_H(v) \le 2$, any $3$-acyclic coloring of $H - v$ leaves a color unused on $N^-_H(v)$, giving $v$ in-degree $0$ in its color class; symmetrically for $d^+_H(v) \le 2$). Since $\Delta^-(H) \le \Delta^-(D) \le 3$, every vertex of $H$ has $d^-_H(v) = 3$. By handshaking,
$$\sum_{v \in V(H)} d^+_H(v) = \sum_{v \in V(H)} d^-_H(v) = 3|V(H)|.$$
Since $d^+_H(v) \ge 3$ everywhere, $d^+_H(v) = 3$ for all $v \in V(H)$, so $H$ is a connected, oriented, $3$-regular digraph. By Directed Brooks' Theorem (Mohar 2010, Theorem 2.3; Harutyunyan–Mohar 2011), every connected digraph with $\max(\Delta^-, \Delta^+) = \Delta \ge 3$ has $\vec{\chi}(H) \le \Delta$ unless $H \cong \overleftrightarrow{K}_{\Delta+1}$. Since $H$ is digon-free, $H \not\cong \overleftrightarrow{K}_4$, so $\vec{\chi}(H) \le 3$, contradiction. $\square$

This places 100% of oriented $\Delta^- \le 3$ digraphs (arbitrary $\Delta^+$) inside the $3$-acyclic digraph class.

### 2.2 Proposition 2.2 (Universal Superdigraph Bound for All $n \ge 9$)
For **every** $n \ge 9$, any $n$-vertex-critical non-$2$-acyclic oriented $\Delta^- \le 3$ digraph $D$ is strongly connected with $\delta^-(D), \delta^+(D) \ge 2$, and augments to a maximal $\Delta^- \le 3$ oriented superdigraph $D^*$ with $k$ saturated-2 vertices ($(d^-, d^+) = (2, n-3)$) satisfying
$$3n - k = \sum_{v \in V} d^+(v) \ge (n - 3)k + 2(n - k) = 2n + (n - 5)k \implies (n - 4)k \le n \implies k \in \{0, 1\}.$$
Note also the scope boundary between global Full Integral SQK and `StrongSim`: Lane 141/146 already rule out every *sink-free* $\Delta^- \le 5$ digraph as a *global* Full Integral SQK min-CE, whereas closing oriented SC $\Delta^- \le 3$ *unconditionally* (without assuming SQK on smaller subdigraphs with sinks) requires proving `StrongSim` or 2-Cover on cores $D_0$ with $\Delta^-(D_0) \le 3$ (open for $n \ge 10$).

### 2.3 Empirical Probe at $n = 10$ (`probe_n10_d3.cpp`, `probe_n10_d3_targeted.cpp`)
- **Random oriented SC $\Delta^- \le 3$ ($n = 10$):** `163,431` SC digraphs $\to$ `3` non-$2$-acyclic, `0/3` fail $3$-acyclicity, `0/3` fail 2-Disjoint-QK $N^+$-Cover (min `25` disjoint cover pairs).
- **Core-9 extensions & perturbations ($n = 10$):** `30,000` tested $\to$ `163` non-$2$-acyclic (including **`79` that are $10$-vertex-critical**), **`0/163`** fail $3$-acyclicity, **`0/163`** fail 2-Disjoint-QK $N^+$-Cover.
- **Tightest $n = 10$ witness `W10_D3` (`[126, 672, 776, 272, 260, 192, 130, 541, 3, 97]`):** Verified in `verify_all.py` (Suite 2) to be oriented, SC, $\Delta^- = 3$, non-$2$-acyclic, **$10$-vertex-critical**, $3$-acyclic, with `18` QKs, `21` disjoint-QK $N^+$-cover pairs, and exact `Fraction` `StrongSim` $\beta(\text{W10\_D3}) = 28/41 \approx 0.6829 > 1/2$.

---

## Target 3 — General Odd Oriented Sink-Free $\Delta^- \le 6$ (Removing the $W_1$-Only Restriction)

### 3.1 Theorem 3.1 (General Odd Oriented SF $\Delta^- \le 6$ Out-Arc Discharging to $L^*$)
Let $D = (V, A)$ be **any** odd-order ($e = 0$), oriented, source-free, sink-free digraph with $\Delta^-(D) \le 6$ satisfying the $V_0 / V_1$ inequality $|S_v| \ge d^+(v) + 2 + \mathbf{1}_{v \in V_1}$ for all $v \in V$ (**no** assumption that $W_1$ is independent, **no** $S_v \subseteq W_1$ restriction, and **no** $W_1 \cap V_0 = \emptyset$ restriction). Define initial charge
$$c(v) = \mu(v) - d^-(v) - 2 - \mathbf{1}_{v \in V_1}, \qquad \mu(v) = |\{u \in V : v \in S_u\}| \le \min_{w \in N^-(v)} d^-(w) \le 6,$$
so $\sum_{v \in V} c(v) \ge 0$.

**Lemma 3.1a (Universal $d^+ \ge 2$ on Positive-Charge $V_0$).** *Every $u \in V_0$ with $c(u) > 0$ has $d^+(u) \ge 2$.*
*Proof.* If $u \in V_0$ has $d^+(u) = 1$, say $N^+(u) = \{w\}$, then every $s \in S_u$ has $N^-(s) = \{w\}$ ($s \in W_1$) and is isolated in $D - \{u, w\}$; since $D$ is oriented and sink-free, $N^+(s) = \{u\}$, so $s \in N^-(u) \cap W_1$. Thus $\mu(u) \le d^-(s) = 1$, giving $c(u) \le 1 - d^-(u) - 2 < 0$. $\square$

**Discharging Rule 1 (General Out-Arc Discharge):**
- Every $u \in W_1 \cup W_2$ with $c(u) > 0$ sends $+1$ along each out-arc.
- Every $u \in W_3 \cap V_0$ with $c(u) > 0$ (necessarily $c(u) = 1, \mu(u) = 6, d^+(u) \ge 2$) sends $+1/2$ along each out-arc.
- Any $w \in W_1 \cap V_0$ with $c(w) = 0$ (so $\mu(w) = 3$) that receives $+1/2$ from its parent in $W_3 \cap V_0$ has $d^+(w) \ge 2$ (same argument: $d^+(w) = 1 \implies \mu(w) \le 1$) and forwards $+1/4$ along each out-arc to $B_1$.

**Theorem 3.1.** *After Rule 1, every vertex $v \notin L^*$ satisfies $c_1(v) \le 0$ (completely eliminating all of $W_2$, $W_3$, $W_{\ge 4}$, and all of $W_1 \setminus L^*$), and every vertex $u \in L^*$ has $c_1(u) = +1$, where*
$$L^* = \big\{ u \in W_1 : d^-(p(u)) = 6 \text{ and } \big((u \in V_1, d^+(u) = 1) \text{ or } (u \in V_0, d^+(u) = 2)\big) \big\}.$$
*(Verified across all `582` sender states and all receiver classes in exact `Fraction` arithmetic in `verify_all.py` Suite 3.)*

Furthermore, at every $u \in L^* \cap V_1$ ($d^+(u) = 1, N^+(u) = \{w\}$), **Theorem 2.1+** forces either $|S_u| \ge 5$ (giving $u$ a $-1$ slack in $V_0/V_1$ that cancels $c_1(u) = +1$ to $0$) or exact Theorem 2.1+ equality: $|S_{\mathrm{iso}}(u)| = 3$, $|Q_0(u) \cap S_u| = 1$ (with unique peeled $q_1$ satisfying $d^+_D(q_1) = 1$), $|P_0(u)| = |Q_0(u)|$, and $I_{\mathrm{cov}}(u) = \emptyset$.

### 3.2 New Infinite Sharpness Family $C_{k,\mu=1}$ (Refuting Pure $V_0/V_1$ + $S_{\mathrm{iso}}$-Clean-Dom Without $S_v \subseteq W_1$)
For every odd $k \ge 5$, define $C_{k,\mu=1}$ on $n = 5k$ (odd) vertices with hubs $h_0, \dots, h_{k-1}$ ($h_i \to h_{i+1}, h_{i+2}$) and $4$ leaves $\ell_{i,1..4}$ per hub ($h_i \to \ell_{i,j} \to h_{i+3} \pmod k$):
- Oriented, source-free, sink-free, $\Delta^- = \Delta^+ = 6$, $V = H \sqcup W_1$, $W_1$ independent.
- Because $N^-(h_{i+3}) = \{h_{i+1}, h_{i+2}, \ell_{i,1..4}\} = N^+(h_i)$, we have $h_{i+3} \in S_{h_i}$ (a **$W_6$ source**!), giving $\mu(h) = 1$ and $|S_{h_i}| = 9 = d^+(h_i) + 3$.
- **Exact verification (`verify_all.py` Suite 3):** For $k = 5, 7, 9$ ($n = 25, 35, 45$), $C_{k,\mu=1}$ achieves **`v0v1_def = 0`** with **$V_0 = \emptyset$** AND **`0` $S_{\mathrm{iso}}$-only Clean-Dom fails** — proving that Lane 155's $S_v \subseteq W_1$ restriction is strictly necessary for pure $V_0/V_1$ + $S_{\mathrm{iso}}$-Clean-Dom!
- **Why $C_{k,\mu=1}$ still fails Full Theorem 2.1+ and Sibling-Leaf:** Peeling from any leaf $\ell_{i,j}$ cascades around the cycle and hits $h_i \in R_0(\ell_{i,j})$ at all $4k/4k$ leaves, putting its 3 sibling leaves into $I_{\mathrm{cov}}(\ell_{i,j})$ (giving `min_thm21 = -12, -18, -26` for $k = 5, 7, 9$ and `4k/4k` $(S_{\mathrm{iso}} \cup I_{\mathrm{cov}})$-domination fails).

### 3.3 Empirical Frontier (General Odd Oriented SF $\Delta^- \le 6$ on Full Theorem 2.1+)
Unseeded C++17 SA (`probe_odd_sf_d6.cpp`, $n \in \{15, 19, 21, 25, 29, 31\}$) found **0 witnesses** passing Theorem 2.1+ (best `thm21_def` = `34` at $n=15$, `55` at $n=19$, `76` at $n=25$, `109` at $n=31$). Closing full general odd oriented SF $\Delta^- \le 6$ unconditionally on Theorem 2.1+ (handling $L^* \cap V_0$ with $d^+ = 2$ and $L^* \cap V_1$ with $I_{\mathrm{cov}} = \emptyset$) remains **OPEN**.
