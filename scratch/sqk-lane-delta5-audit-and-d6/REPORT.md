# Independent Audit of Lane 120 ($\Delta^+(D) \le 5$ Full Integral SQK) & Directed-Arc Theorem U+ at $\Delta^+(D) = 6$

## Executive Summary

1. **Target 1 — Independent Audit Verdict on Lane 120 (`sc_21696891674af01de533d6d4760d94b618fda7a5527da5e8def17add2995e4b4` / `thr_872dff4f16d342aebf154ef0e767f274`): 100% AIRTIGHT.**
   Every single step of **Theorem 1 (Theorem U+)**, **Theorem 2 ($\Delta^+(D) \le 5$ structural theorem, Lemmas 2.1–2.5 + final 4-line kill)**, and **Theorem 2B ($O(n^3)$ constructive Full Integral SQK $|Q| \le \lfloor n/2 \rfloor$ for all finite loopless source-free $\Delta^+(D) \le 5$ digraphs with arbitrary digons and arbitrary sinks)** was independently re-derived from scratch and stress-tested on **60,000** diverse $\Delta^+(D) \le 5$ digraphs (**128,834** recursive calls, **99,241** $T(v) \neq \emptyset$ steps, **108,825** CSC isolated-source prunings, **0** failures) plus **1,000,000** adversarial SA steps (**0** violations). No gap or edge-case defect exists.
2. **Target 2 — Directed-Arc Theorem U+ & Theorem U++ at $\Delta^+(D) = 6$:**
   - Formalized **Directed-Arc Theorem U+** (lifting an arc $u \to x_1$ with Airtight CSC and minimal $S_{\mathrm{dom}}$) and the strictly stronger **Theorem U++ / Directed-Arc Theorem U++** (replacing $Q_0 = S$ in Branch 1 / Outcome $(1, 1)$ with a minimal subset $S_{\mathrm{rep}} \subseteq S$ that 1-dominates $T$ and 2-dominates $S$).
   - **Standard Directed-Arc Theorem U+ is SHARPLY REFUTED on oriented strongly connected sink-free $\Delta^+(D) = 6$ digraphs** by `SL-C_3[I_3]+3p` ($n = 36$: `U+ = -2`, `ArcU+ = -2` on all 108 arcs) and `SL-C_3[I_4]+2p` ($n = 36$: `U+ = -1`, `ArcU+ = -1` on all 120 arcs), although it rescues `SL-C_3[I_2]+4p` ($n = 30$: `U+ = -1`, `ArcU+ = +4`).
   - **Even BOTH Theorem U++ AND Directed-Arc Theorem U++ are SHARPLY REFUTED on arbitrary-sink oriented $\Delta^+(D) = 6$ digraphs** by the new explicit witness **`Cay(Z_12, {1, 3, 7}) + 3sinks`** ($n = 48$, oriented, source-free, $\Delta^+ = 6$, 12 hubs forming a 3-regular bipartite triangle-free Cayley digraph + 36 sinks with $d^-(z) = 1$), which attains exact margin **`-2`** on **every** vertex and **every** arc under all four engines (`U+`, `ArcU+`, `U++`, `ArcU++`).
   - **Surviving frontier at $\Delta^+(D) = 6$:** On **sink-free** $\Delta^+(D) \le 6$ digraphs (oriented and with digons), **Theorem U++** rescues `SL-C_3[I_2]+4p` (`+11`), `SL-C_3[I_3]+3p` (`+12`), `SL-C_3[I_4]+2p` (`+11`), and `SL-T_5[I_2]+2p` (`+5`), with **0 / 600,000** SA violations (min observed `max_U++ = +2`). However, because Airtight CSC can create sinks in $H^*$, closing $\Delta^+(D) \le 6$ via `U++` would still require a separate sink-elimination mechanism.

---

## Target 1 — Line-by-Line Independent Audit of Lane 120

### 1.1 Audit of Theorem 1 (Theorem U+, Arbitrary $T(v)$ via Airtight CSC)

For any finite loopless source-free digraph $D = (V, A)$ ($n \ge 2$) and non-sink $v \in W$, define $N^+[v] = \{v\} \cup N^+(v)$, $S(v) = \{w \in V \setminus N^+[v] : N^-(w) \subseteq N^+[v]\}$, $T(v) = N^+(S(v)) \setminus (N^+[v] \cup S(v))$, $U(v) = N^+[v] \cup S(v) \cup T(v)$, $\Delta(v) = |S(v)| - d^+(v)$, $a_1(v) = \mathbf{1}[v \notin N^+(S(v))]$, and $H_0 = D - U(v)$.

Every potential failure point was checked:

1. **Independence of $Q_0 = \{v\} \cup S_{\mathrm{dom}}$ (Branch 2: $a_1(v) = 1$ and $v \notin N^+(Q')$):**
   - $S(v)$ is independent because $s_1 \to s_2$ ($s_1, s_2 \in S(v)$) would give $s_1 \in N^-(s_2) \subseteq N^+[v]$, contradiction.
   - No arc $v \to S(v)$ because $S(v) \cap N^+[v] = \emptyset$.
   - No arc $S_{\mathrm{dom}} \to v$ because $a_1(v) = 1 \iff v \notin N^+(S(v))$ and $S_{\mathrm{dom}} \subseteq S(v)$.
   - **Verdict: Airtight.**
2. **Independence between $Q_0$ and $Q' = Q_{\mathrm{cur}} \cup Q^* \subseteq V(H_0)$:**
   - $N^-(S(v)) \subseteq N^+[v] \subseteq U(v) \implies$ no arc $H_0 \to S(v)$.
   - $N^+(S(v)) \subseteq N^+[v] \cup S(v) \cup T(v) = U(v)$ (by exact definition of $T(v)$) $\implies$ no arc $S(v) \to H_0$.
   - In Branch 2, $N^+(v) \subseteq U(v)$ rules out $v \to Q'$ and $v \notin N^+(Q')$ rules out $Q' \to v$.
   - **Verdict: Airtight.**
3. **Airtight CSC source-coverage invariant in BOTH branches:**
   - Any source $w$ of $H_0$ has $\emptyset \neq N^-_D(w) \subseteq U(v)$. Since $N^+(S(v)) \cap H_0 = \emptyset$, $N^-_D(w) \subseteq N^+[v] \cup T(v)$. If $N^-_D(w) \cap T(v) = \emptyset$, then $N^-_D(w) \subseteq N^+[v]$, forcing $w \in S(v) \subseteq U(v)$, contradiction. Thus **every source of $H_0$ has an in-neighbor in $T(v)$**, hence is 2-dominated by $Q_0$ in **both** Branch 1 ($T(v) \subseteq N^+(S(v))$) and Branch 2 ($T(v) \subseteq N^+(S_{\mathrm{dom}})$).
   - By induction on CSC iterations, Rule (i) deletes isolated sources ($d^+_H(u) = 0$), which have no out-neighbors in $H$ and therefore never create new sources or enter $N^-_D(w)$ for any later $w \in H$. Any source $w$ encountered in a later iteration has $N^-_D(w) \subseteq U(v) \cup \bigcup_{q \in Q_{\mathrm{cur}}} N^+[q]$, so $w$ is either already a source of $H_0$ (2-dominated by $Q_0$) or in $N^+(q) \cup N^{++}(q)$ for some $q \in Q_{\mathrm{cur}}$ (2-dominated by $Q_{\mathrm{cur}}$).
   - Rule (ii) adds non-isolated source $w$ ($d^+_H(w) \ge 1$) to $Q_{\mathrm{cur}}$ and deletes $N^+_H[w]$ ($\ge 2$ vertices), maintaining independence of $Q' = Q_{\mathrm{cur}} \cup Q^*$ and $2|Q_{\mathrm{cur}}| \le |V(H_0)| - |V(H^*)|$.
   - **Verdict: Airtight.**
4. **2-Domination of $U(v)$:**
   - Branch 1 ($a_1(v) = 0$ or $v \in N^+(Q')$, $Q_0 = S(v)$): $v$ is 1-dominated by $Q_0 \cup Q'$, so $N^+(v)$ is 2-dominated; $S(v) = Q_0$; $T(v) \subseteq N^+(Q_0)$.
   - Branch 2 ($a_1(v) = 1$ and $v \notin N^+(Q')$, $Q_0 = \{v\} \cup S_{\mathrm{dom}}$): $v \in Q_0$; $N^+(v) \subseteq N^+(v)$; every $s \in S(v)$ has $\emptyset \neq N^-(s) \subseteq N^+(v)$ so $S(v) \subseteq N^{++}(v)$; $T(v) \subseteq N^+(S_{\mathrm{dom}})$.
   - **Verdict: Airtight.**
5. **Exact size & parity bound ($2|Q| \le n$, all $n$, even & odd):**
   - $2|Q'| \le |V(H_0)| = n - |U(v)|$ with $|U(v)| = 1 + d^+(v) + |S(v)| + |T(v)|$ (including $H^* = \emptyset$ where $|Q^*| = 0$).
   - Branch 1: $|U(v)| - 2|S(v)| = 1 + |T(v)| - \Delta(v) \ge 0 \iff \Delta(v) - |T(v)| \le +1$.
   - Branch 2: $|S_{\mathrm{dom}}| \le \min(|S(v)|, |T(v)|)$ gives $|U(v)| - 2|Q_0| \ge (d^+(v) - 1) + ||S(v)| - |T(v)|| \ge 0$ unconditionally for every $v \in W$ ($d^+(v) \ge 1$).
   - **Verdict: Airtight.**

### 1.2 Audit of Theorem 2 ($\Delta^+(D) \le 5$ Structural Theorem) & Theorem 2B

Assuming $\Delta(u) - |T(u)| \ge 2$ for all $u \in W$, let $\Delta^* = \min_{u \in W}\Delta(u) \ge 2$, $\epsilon(u) = \Delta(u) - \Delta^*$, and $M = \{v \in W : \epsilon(v) = 0\} \neq \emptyset$.

1. **Unified Digon/Sink Inequality $(\dagger)$:**
   For any $u \in W$ and $x \in N^+(u) \cap W$, define $A_x(u) = N^+(x) \cap S(u)$, $B_x(u) = N^+(x) \setminus S(u)$ (crucially, if $x \to u$ is a digon then $u \in B_x(u)$), $S_A(x; u) = \{w \in S(x) : N^-(w) \subseteq A_x(u)\}$, and $S_B(x; u) = S(x) \setminus S_A(x; u)$.
   - Any $w \in S_A(x; u) \setminus \{u\}$ has $\emptyset \neq N^-(w) \subseteq S(u)$. It cannot lie in $N^+(u)$ (else $u \in N^-(w) \subseteq S(u)$, impossible) nor in $S(u)$ (independent), so $S_A(x; u) \setminus \{u\} \subseteq T(u)$ unconditionally, even with arbitrary digons.
   - $S_B(x; u) = \bigcup_{y \in B_x(u)} (N^+(y) \cap S(x))$, giving $(\dagger)$: $|S(x)| \le \mathbf{1}[u \in S_A(x; u)] + |S_A(x; u) \setminus \{u\}| + \sum_{y \in B_x(u)} c_y(x)$ (with $c_y(x) = 0$ if $y$ is a sink).
   - **Verdict: Airtight.**
2. **Lemmas 2.1–2.3 (Domino Cascade $C(e) \le \min(5, 2 + \lfloor e/2 \rfloor)$):**
   - $(\dagger)$ yields $\sum_{y \in B_x(u)}(c_y(x) - 1) \ge c_x(u) + \epsilon(x) + 1 - \epsilon(u)$.
   - $c = 5 \implies b = 0 \implies e \ge 6$; $c = 4 \implies b \le 1 \implies C(0), C(1), C(2) \le 3$.
   - $(0, 3)$ leaves only $\epsilon(x) = 0, b = 2, c_{y_1}(x) = c_{y_2}(x) = 3$ with equality in $(\dagger)$, forcing $u \in S_A(x; u)$ ($y_1 \not\to u$) and, by repeating on $(x, y_1)$, $x \in S_A(y_1; x) \implies u \in N^-(x) \subseteq N^+(y_1)$ ($y_1 \to u$), contradiction. Hence $C(0) \le 2$, which kills $(3, 4)$ so $C(3) \le 3$.
   - $(1, 3)$ then leaves only $\epsilon(x) = 1, b = 2, c_{y_1}(x) = c_{y_2}(x) = 3$ with equality in $(\dagger)$, killed by the same 4-line contradiction. Hence $C(1) \le 2$ and $C(e) \le \min(5, 2 + \lfloor e/2 \rfloor)$ for all $e \ge 0$.
   - **Verdict: Airtight.**
3. **Lemmas 2.4–2.5 & Final 4-Line Kill:**
   - For any $v \in M$, $\sum_{x \in N^+(v)} c_x(v) \ge d^+(v) + 2$ and $C(0) \le 2$ yield $x \in N^+(v)$ with $c_x(v) = 2$.
   - $(\dagger)$ gives $\sum_{i=1}^b (c_i - 1) \ge e + 3$, immediately killing $b \le 2$ ($d^+(x) \le 4$) since $2C(e) < e + 5$ for all $e \ge 0$, as well as $e = 1$ and $e \ge 10$ for $b = 3$.
   - For every $y_i \in B_x(v)$ with $c_i \ge 1$, $y_i \in W \implies \sum_z c_z(y_i) \ge d^+(y_i) + 2 \implies C_i := C(\epsilon(y_i)) \ge 2$ automatically (and even if $C_i \le 1$, $L_i \ge \Delta^* + c_i - 1$). Thus for $c_i \in \{3, 4, 5\}$, $L_i = |S_A(y_i; x) \setminus \{x\}| \ge \Delta^* + (c_i - 3)C_i$.
   - Any $w \in (S_A(y_i; x) \setminus \{x\}) \cap (S_A(y_j; x) \setminus \{x\})$ satisfies $\emptyset \neq N^-(w) \subseteq Q_{ij} := A_{y_i}(x) \cap A_{y_j}(x)$, so $|S_i \cap S_j| \le q_{ij} \min(C_i, C_j)$ (valid regardless of arcs between $y_i, y_j$ or digons with $x$).
   - Exact integer verification (`verify_all.py` Suite 2) confirms **0** pairwise survivors across all $e \in \{2, \dots, 9\}$.
   - The sole survivor $e = 0$ forces $x \in M$, $c_{y_1}(x) = 2$, and equality in $(\dagger)$ (hence $v \in S_A(x; v) \implies y_1 \not\to v$); repeating on $(x, y_1)$ gives $x \in S_A(y_1; x) \implies v \in N^-(x) \subseteq N^+(y_1)$, contradiction.
   - **Theorem 2B:** $\Delta^+(H^*) \le \Delta^+(D) \le 5$ is hereditary, so Theorems 1 + 2 yield an $O(n^3)$ constructive proof of $|Q| \le \lfloor n/2 \rfloor$ for all finite loopless source-free $\Delta^+(D) \le 5$ digraphs.
   - **Verdict: 100% AIRTIGHT.**

---

## Target 2 — Directed-Arc Theorem U+ & Theorem U++ at $\Delta^+(D) = 6$

### 2.1 Formalization of Directed-Arc Theorem U+ and Theorem U++

For a directed arc $u \to x_1$, set $N^+[u, x_1] = N^+[u] \cup N^+(x_1)$, $S = \{w \notin N^+[u, x_1] : N^-(w) \subseteq N^+[u, x_1]\}$, $T = N^+(S) \setminus (N^+[u, x_1] \cup S)$, $U = N^+[u, x_1] \cup S \cup T$, $S_{1,\mathrm{only}} = \{s \in S : N^-(s) \cap N^+(x_1) = \emptyset\}$, and $S_{2,\mathrm{only}} = \{s \in S : N^-(s) \cap N^+(u) = \emptyset\}$. After running Airtight CSC on $H_0 = D - U$ and recursing on $H^*$ to get $Q' = Q_{\mathrm{cur}} \cup Q^*$ ($2|Q'| \le n - |U|$), let $(b_u, b_x) = (\mathbf{1}[u \in N^+(Q')], \mathbf{1}[x_1 \in N^+(Q')])$ and $(a_u, a_x) = (\mathbf{1}[u \notin N^+(S)], \mathbf{1}[x_1 \notin N^+(S)])$:

- **Directed-Arc Theorem U+:** Lifts $Q'$ by choosing $Q_0 = S$ when both $u, x_1$ are 1-dominated by $Q' \cup S$; $Q_0 = \{u\} \cup S_{2,\mathrm{only}} \cup S_{\mathrm{dom}}(T \setminus N^+(S_{2,\mathrm{only}}))$ whenever $b_u = 0, a_u = 1$ (note $u \in Q_0$ already 1-dominates $x_1$ and 2-dominates $N^+(x_1)$, covering both $b_x = 0$ and $b_x = 1$!); and $Q_0 = \{x_1\} \cup S_{1,\mathrm{only}} \cup (\{s^*\} \text{ if } b_u = 0) \cup S_{\mathrm{dom}}(\dots)$ when $b_x = 0, a_x = 1$. Fires iff $\min_{(b_u, b_x)} (|U| - 2|Q_0|) \ge 0$.
- **Theorem U++ / Directed-Arc Theorem U++:** In every branch where $Q_0 \subseteq S$ (or $\{v\} \cup S'$), replaces full $S$ with a minimal subset $S_{\mathrm{rep}} \subseteq S$ that 1-dominates the required 1-targets ($T$, plus $u$ or $x_1$ if needed) and 2-dominates the required 2-targets ($S$, $S_{1,\mathrm{only}}$, or $S_{2,\mathrm{only}}$) via paths $s \to y \to s'$ inside $D$.

### 2.2 Exact $\Delta^+(D) = 6$ Boundary Results

| Witness | $n$ | Class ($\Delta^+ = 6$) | Single `U+` | `ArcU+` | Single `U++` | `ArcU++` | Verdict |
|---|---:|---|---:|---:|---:|---:|---|
| `SL-C_3[I_2]+4p` | 30 | Oriented SC sink-free | `-1` | `+4` | `+11` | `+22` | `ArcU+` & `U++` rescue |
| `SL-C_3[I_3]+3p` | 36 | Oriented SC sink-free | `-2` | **`-2`** | `+12` | `+20` | **Refutes `U+` & `ArcU+`** |
| `SL-C_3[I_4]+2p` | 36 | Oriented SC sink-free | `-1` | **`-1`** | `+11` | `+19` | **Refutes `U+` & `ArcU+`** |
| `T_7[I_1]+3sinks` | 28 | Oriented, 21 sinks ($d^- = 1$) | `-2` | `+2` | **`-2`** | `+8` | **Refutes `U++`** |
| `Cay(Z_12,{1,3,7})+3sinks` | 48 | Oriented, 36 sinks ($d^- = 1$) | **`-2`** | **`-2`** | **`-2`** | **`-2`** | **Refutes ALL FOUR** |

**Why `Cay(Z_12, {1, 3, 7}) + 3sinks` ($n = 48$) refutes all four engines:**
The 12 hubs form $\mathrm{Cay}(\mathbb{Z}_{12}, \{1, 3, 7\})$, a 3-regular bipartite (hence triangle-free) oriented digraph, and each hub has 3 private sinks ($d^+ = 6$). For every hub $u$, $H - N^+_H[u]$ is source-free, so $S(u)$ is 9 sinks, $T(u) = \emptyset$, $S_{\mathrm{rep}} = S(u)$, giving $|U(u)| - 2|S(u)| = 16 - 18 = -2$. For every hub-to-hub arc $u \to a$, bipartiteness forces $|N^+_H[u, a]| = 7$ and $H - N^+_H[u, a]$ is source-free on the remaining 5 hubs, so $|N^+[u, a]| = 13$, $S(u \to a)$ is 15 sinks, $T(u \to a) = \emptyset$, $S_{\mathrm{rep}} = S(u \to a)$, giving Outcome $(1, 1)$ margin $(13 + 15) - 30 = -2$.

---

## Verification Receipts

- `python3 scratch/sqk-lane-delta5-audit-and-d6/verify_all.py`: exit code `0` (all 3 exact suites pass).
- `audit_delta5_stress.cpp`: **60,000 / 60,000** random $\Delta^+(D) \le 5$ digraphs (128,834 recursive calls, 99,241 $T \neq \emptyset$ steps, 108,825 CSC isolated-source prunings, 0 failures) + **1,000,000** adversarial SA steps (0 violations).
- `probe_d6_arc_uplus.cpp`, `probe_d6_uplusplus.cpp`, `test_d6_sharp_refutation.cpp`, `probe_d6_sf_uplusplus.cpp`: exact refutations at $\Delta^+ = 6$ and **0 / 600,000** SA violations of `U++` on sink-free $\Delta^+(D) \le 6$.
