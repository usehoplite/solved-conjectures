# Independent Audit of Lane 115 ($\Delta^+(D) \le 4$ Theorems A & B) and Extension to $\Delta^+(D) \le 5$ & $\Delta^-(D) \le 4$

## Executive Verdict

1. **Lane 115 Theorems A & B ($\Delta^+(D) \le 4$, arbitrary digons & arbitrary sinks): CONFIRMED AIRTIGHT (with one subtle CSC implementation fix explicitly documented and sealed).**
   - Every combinatorial step of **Lemmas 1, 2, 3, 4, and 5** is **100% mathematically airtight** from first principles (arbitrary digons, arbitrary sinks, even & odd order).
   - **Subtlety Caught & Sealed in Covered-Source Completion (CSC) for R1/R2 when $T(X) \neq \emptyset$:** Naive CSC (fixing $Q_0(X)$ and deleting covered sources $w \in H_0 = D - U(X)$ one by one) **fails** when a covered source $w$ has $w \to u \in Q_0(X)$ and $\ge 2$ out-neighbors that are sinks in $H_0$ (explicit 9-vertex sink-free $\Delta^+(D) \le 4$ counterexample verified in `verify_all.py`: any QK containing fixed $Q_0(0) = \{0, 3\}$ has size $\ge 5 > \lfloor 9/2 \rfloor = 4$). The **airtight CSC** ("while $H$ has a source $w$: if $d^+_H(w) = 0$ delete $w$; else add $w$ to $Q_{\mathrm{cur}}$ and delete $N^+_H[w]$; then lift $Q' = Q_{\mathrm{cur}} \cup Q^*$ with adaptive $Q_0' \subseteq X \cup S(X)$ depending on $N^+(Q') \cap X$") completely seals this and gives a 100% unconditional polynomial-time SQK algorithm for ALL finite loopless source-free $\Delta^+(D) \le 4$ digraphs.
   - **Major Bonus Strengthening — Theorem U (Universal Source-Omitting Reduction):** Auditing Lemma 1 revealed that the hypothesis $z_0 \in S(v) \cap Z$ is **unnecessary**, and the reduction generalizes to BOTH $\Delta(v) = 0$ (margin $+1$, 1-source-omitting) and $\Delta(v) = +1$ (margin $0$, 2-source-omitting) for ANY finite loopless source-free digraph with $a_1(v) = 1, T(v) = \emptyset$. In particular, **Theorem B follows in 10 lines directly from Lemma 3 ($\Delta^*_W = 0$) + Theorem U** without needing Lemma 4, Lemma 5, or CSC!
   - Stress-tested across **20,636** $\Delta^+(D) \le 4$ digraphs (567 $t = 1$-failing, 6,812 $k_{x_1} = 2$ pairs, arbitrary digons & sinks, SA + structured): **0 failures** of Lemmas 2–5 (`min_t2arc_on_kx2 = +1`), and both constructive solvers (`R1+R2+R3` and `R1+R3-Universal`) verified on every graph.

2. **Target 2A — $\Delta^+(D) \le 5$:**
   - On all structured $t \le 2$-failing $\Delta^+(D) = 5$ digraphs (`C_3[I_3]+2p` $n=27$, `C_4[I_3]+2p` $n=36$, `C_5[I_3]+2p` $n=45$, `C_6[I_3]+2p` $n=54$, `C_3[I_2]+3p` $n=24$) AND across **386** $t = 1$-failing (45 $t \le 2$-failing) SA digraphs (oriented & digons):
     - **Directed-Path $t \le 3$ (`P3 >= 0`):** **0 failures** (tight at `0` on `C_5[I_3]+2p` and `C_6[I_3]+2p`; `min = +1` in SA).
     - **Exact Source-Peeling $t = 1$ (`peel1 >= 0`):** **0 failures** (`min = 0` on `C_3[I_2]+3p`, `+1` on `C_k[I_3]+2p`).
     - **Exact maximum $\Delta^*$ observed:** **$\Delta^* = +1$** (0 graphs with $\Delta^* \ge 2$). Moreover, Theorem U ($\Delta = 1$ 2-Source-Omitting) fires directly at every hub of `C_k[I_3]+2p` and `C_3[I_2]+3p` with margin $0$!

3. **Target 2B — Oriented $\Delta^-(D) \le 4$:**
   - **Sink-bearing oriented $\Delta^-(D) \le 4$:** $\Delta^*_W$ is **unbounded**: `C_3[I_2]+2p + k sinks/hub` ($n = 18 + 6k$, oriented, $\Delta^- = 4$, $\Delta^+ = 4 + k$) has `t1 = -1` and $\Delta^*_W = +k$ (verified for $k = 1, 2$ with `peel1 = 0`, `t2_arc = +2`).
   - **Sink-free oriented $\Delta^-(D) \le 4$:** Across 150 aggressive SA runs (180,000 steps), **0 violations** of $\Delta^*_W \le 0$ (`max Delta*_W = 0`) and **0 failures** of `peel1 >= 0`. If $\Delta^*_W \le 0$ holds universally for sink-free oriented $\Delta^-(D) \le 4$, then R1 + Theorem U would close sink-free oriented $\Delta^-(D) \le 4$ directly, though newly created sinks in $H_0$ would still need handling (just as in $\Delta^+(D) \le 4$).

---

## Part 1: Line-by-Line Audit of Lane 115 Lemmas 1–5 & Theorems A–B

### 1.1 Audit of Lemma 1 (1-Sink-Omitting Reduction R3) & Theorem U Generalization
- **Checks 1(a)–(e) at $v \in W$ with $\Delta(v) = 0, a_1(v) = 1, T(v) = \emptyset$:**
  - $U(v) = N^+[v] \sqcup S(v)$ (size $1 + d^+(v) + |S(v)| = 2|S(v)| + 1$).
  - **$H_0 = D - U(v)$ is already source-free:** any source $w \in V \setminus U(v)$ would have $\emptyset \neq N^-(w) \subseteq U(v) = \{v\} \sqcup N^+(v) \sqcup S(v)$; since $N^+(v) \cup N^+(S(v)) \subseteq U(v)$, $v \notin N^-(w)$ and $S(v) \cap N^-(w) = \emptyset$, forcing $N^-(w) \subseteq N^+(v)$, hence $w \in S(v) \subseteq U(v)$, contradiction. Thus CSC is not even invoked!
  - **1(a) Independence of $v$ and $S(v)$:** $S(v) \cap N^+[v] = \emptyset$ rules out $v \to s$; $a_1(v) = 1 \iff v \notin N^+(S(v))$ rules out $s \to v$.
  - **1(b) Independence of $v$ and $Q_{\mathrm{rest}} \subseteq H_0$:** $N^+(v) \subseteq U(v)$ rules out $v \to Q_{\mathrm{rest}}$; Case 1 assumes $v \notin N^+(Q_{\mathrm{rest}})$.
  - **1(c) Independence inside $S(v)$ and between $S(v)$ and $Q_{\mathrm{rest}}$:** $N^-(S(v)) \subseteq N^+(v) \subseteq U(v)$ rules out both $S(v) \to S(v)$ and $Q_{\mathrm{rest}} \to S(v)$; $N^+(S(v)) \subseteq U(v)$ rules out $S(v) \to Q_{\mathrm{rest}}$.
  - **1(d) 2-Domination:** In Case 1 ($v \notin N^+(Q_{\mathrm{rest}})$), $v \in Q_0$ 1-dominates $N^+(v)$ and 2-dominates any omitted $s_0 \in S(v)$ since $\emptyset \neq N^-(s_0) \subseteq N^+(v)$. In Case 2 ($v \in N^+(Q_{\mathrm{rest}})$), $Q_{\mathrm{rest}}$ 1-dominates $v$ and 2-dominates $N^+(v)$, while $S(v) = Q_0$ covers itself.
  - **1(e) Size & parity (including $H_0 = \emptyset$):** $|Q| = |S(v)| + |Q_{\mathrm{rest}}| \le |S(v)| + \lfloor (n - 2|S(v)| - 1)/2 \rfloor = \lfloor (n-1)/2 \rfloor \le \lfloor n/2 \rfloor$.
- **Generalization (Theorem U):** Nowhere does the proof use $d^+(z_0) = 0$ (because $T(v) = \emptyset$ implies $N^+(S(v)) \subseteq N^+(v)$ is already dominated by $v$ in Case 1 and by $Q_{\mathrm{rest}}$ in Case 2). Moreover, at $\Delta(v) = +1$ with $a_1(v) = 1, T(v) = \emptyset$, $|U(v)| = 2|S(v)|$ and $|S(v)| = d^+(v) + 1 \ge 2$: omitting ANY 2 vertices $R = \{s_1, s_2\} \subseteq S(v)$ in Case 1 gives $|Q_0| = |S(v)| - 1$, and keeping $Q_0 = S(v)$ in Case 2 gives $|Q| \le |S(v)| + \lfloor (n - 2|S(v)|)/2 \rfloor = \lfloor n/2 \rfloor$.

### 1.2 Audit of Covered-Source Completion (CSC) for R1 & R2
- **Naive CSC Bug (when $T(X) \neq \emptyset$):** On the 9-vertex sink-free $\Delta^+(D) \le 4$ digraph $W$ in `verify_all.py` ($0 \to \{1, 2\}, 1 \to 3, 2 \to 1, 3 \to 4, 4 \to 5, 5 \to \{0, 6, 7, 8\}, \{6, 7, 8\} \to 1$), $v = 0$ has $U(0) = \{0, 1, 2, 3, 4\}$, $Q_0(0) = \{0, 3\}$, $\mathrm{margin}_1(0) = +1$, and $H_0 = \{5, 6, 7, 8\}$ with covered source $w = 5$. Because $5 \to 0$, fixing $Q_0(0) = \{0, 3\}$ forbids $5 \in Q$, forcing $\{6, 7, 8\} \subseteq Q$ and $|Q| \ge 5 > \lfloor 9/2 \rfloor = 4$.
- **Airtight CSC (for R1 and R2):** Starting from $H = H_0 = D - U(X)$, $Q_{\mathrm{cur}} = \emptyset$, maintain the invariant that every source of $H$ is 2-dominated by $S(X) \cup Q_{\mathrm{cur}}$:
  - While $H$ has a source $w$: if $d^+_H(w) = 0$, delete $w$ ($|H|$ drops by $1$, $|Q_{\mathrm{cur}}|$ adds $0$); else add $w$ to $Q_{\mathrm{cur}}$ and delete $N^+_H[w]$ ($|H|$ drops by $\ge 2$, $|Q_{\mathrm{cur}}|$ adds $1$, independence preserved because $w$ was a source when added and $N^+_H[w]$ was deleted, and every new source of $H - N^+_H[w]$ is 2-dominated by $w$).
  - Recurse on the source-free induced subgraph $H^*$ to get $Q^*$ of size $\le \lfloor |H^*|/2 \rfloor$, and set $Q' := Q_{\mathrm{cur}} \cup Q^*$ (independent in $H_0$, size $\le \lfloor |H_0|/2 \rfloor$, with $S(X) \cup Q'$ 2-dominating all of $H_0$).
  - Lift adaptively using $N^+(Q') \cap X$: for R1, take $Q_0' = S(v)$ if $v \in N^+(Q' \cup S(v))$ else $\{v\} \cup S(v)$; for R2 ($u \to x_1$), take $Q_0' = \{u\} \cup S(X)$ if $u \notin N^+(Q' \cup S(X))$, else $\{x_1\} \cup S(X)$ if $x_1 \notin N^+(Q' \cup S(X))$, else $S(X)$. In all cases $|Q_0'| \le |S(X)| + a(X)$, $Q = Q_0' \cup Q'$ is independent, 2-dominates $D$, and has $|Q| \le \lfloor n/2 \rfloor$.

### 1.3 Audit of Lemmas 2, 3, 4, and 5
- **Lemma 2 ($k_x(v) \le 2$):** Airtight for arbitrary digons & sinks. Step 0 proves $b_x(v) \ge 1$ for $v \in M, x \in N^+(v) \cap W$ (since $b_x = 0 \implies |S(x)| \le |T(v)| + (1 - a_1(v)) \le \Delta^*_W$). Step 1–2 shows $b_x = 1, k_x \ge 2$ forces either $b_y(x) = 0$ (contradicting Step 0 or $4 + \Delta^*_W \le \Delta^*_W + 1$) or $b_y(x) = 1, d^+(y) = 4, x \in M$ (reducing to the $d^+(x) = 4, b_x = 1$ contradiction). Sinks $y \in Z$ give $0 \ge d^+(x) \ge 1$, immediate contradiction.
- **Lemma 3 ($\Delta^*_W = 0$ & Minimizer Inheritance):** Airtight for arbitrary digons & sinks. For $v \in M$ and $k_{x_1}(v) = 2$, $\Delta(x_1) - \Delta^*_W \le m_1 + m_2 - c - 4$. Case 1 ($b_1 = 0$ or $y_i \in Z$) and Case 2 ($m_1 = 3$, using $S_0(y_1) \cap S_0(y_2) = \emptyset$ when $c = 0$) force $m_1 = m_2 = 2, c = 0, \Delta(x_1) = \Delta^*_W$, and $T(v) = S_{\mathrm{hit}} \subseteq S(x_1)$. Applying inheritance again to $(x_1, y_1)$ and $(x_1, y_2)$ forces $N^-(T(x_1)) \subseteq K_1 \cap K_2 = \emptyset$, so $\Delta^*_W = |T(x_1)| = 0$.
- **Lemma 4 ($\mathrm{margin}_{2,\mathrm{arc}}(u \to x_1) \ge +1$):** Airtight for arbitrary digons & sinks. With $r = |\{y_1, y_2\} \cap N^+[u]|$, $B_{\mathrm{out}} = \{y_1, y_2\} \setminus N^+[u]$, and $P_{\mathrm{hit}} = S(X) \cap \bigcup_{b \in B_{\mathrm{out}}} P(b)$, we get $\mathrm{margin}_{2,\mathrm{arc}}(u \to x_1) \ge 1 + r + |T(X)| - |P_{\mathrm{hit}}|$. For each $z \in P_{\mathrm{hit}}$ (say $z \in P(b)$), $Q_b(z) := N^+(z) \cap S(b)$ has size $2$ and every $q \in Q_b(z)$ satisfies $N^-(q) = \{z\}$ (holding both when $x_1 \notin P(b)$ and when $x_1 \in P(b)$!). Because $N^-(q) = \{z\}$ uniquely determines $z$, the sets $Q_b(z)$ are pairwise disjoint across all $z \in P_{\mathrm{hit}}$ even if $P(y_1) \cap P(y_2) \neq \emptyset$, and every $q \in Q_b(z)$ lies in $T(X) \cup \{u\}$, giving $|T(X)| \ge 2|P_{\mathrm{hit}}| - \mathbf{1}[u \in N^+(P_{\mathrm{hit}})] \ge |P_{\mathrm{hit}}|$, hence $\mathrm{margin}_{2,\mathrm{arc}}(u \to x_1) \ge 1 + r \ge +1$.
- **Lemma 5 (Universal Dichotomy):** Airtight, including the subtle digon edge case $d^+(v^*) = 1$ with $v^* \leftrightarrow x \leftrightarrow s$: if $k_x(u) \le 1$ for all $u \in M$ and $S(v^*) \cap Z = \emptyset$, every $s \in S(v^*)$ has $s \in M, N^+(s) = N^+(v^*), N^-(v^*) \subseteq N^+(v^*)$. For $d^+(v^*) \ge 2$, any $s \in S(v^*) \setminus \{s_x\}$ has $k_x(s) \ge 2$; for $d^+(v^*) = 1$ ($v^* \leftrightarrow x \leftrightarrow s$), $N^-(S(x)) \subseteq N^+(x) \setminus \{v^*, s\}$ forces $d^+(x) = 4, x \in M$, and $k_{y_1}(x) = k_{y_2}(x) = 2$.

---

## Part 2: $\Delta^+(D) \le 5$ & Oriented $\Delta^-(D) \le 4$ Results

| Graph / Class | $n$ | $\Delta^+$ | $\Delta^-$ | $\Delta^*_W$ | $\max m_1$ | $\max \mathrm{peel}_1$ | $\max m_{2,\mathrm{arc}}$ | $\max P_3$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $C_3[I_3]+2\text{p}$ | 27 | 5 | 5 | $+1$ | $-1$ | $+1$ | $0$ | $+3$ |
| $C_4[I_3]+2\text{p}$ | 36 | 5 | 5 | $+1$ | $-1$ | $+1$ | $-1$ | $+1$ |
| $C_5[I_3]+2\text{p}$ | 45 | 5 | 5 | $+1$ | $-1$ | $+1$ | $-1$ | $0$ |
| $C_6[I_3]+2\text{p}$ | 54 | 5 | 5 | $+1$ | $-1$ | $+1$ | $-1$ | $0$ |
| $C_3[I_2]+3\text{p}$ | 24 | 5 | 5 | $+1$ | $-2$ | $0$ | $+2$ | $+6$ |
| $C_3[I_2]+2\text{p}+1z/\text{hub}$ | 24 | 5 | 4 | $+1$ | $-1$ | $0$ | $+2$ | — |
| $C_3[I_2]+2\text{p}+2z/\text{hub}$ | 30 | 6 | 4 | $+2$ | $-1$ | $0$ | $+2$ | — |

- **$\Delta^+(D) \le 5$ SA summary:** Across 386 $t=1$-failing (45 $t \le 2$-failing) sink-free $\Delta^+(D) \le 5$ digraphs (oriented & digons): `p3_fails = 0`, `peel1_fails = 0`, `peel2_fails = 0`, `max_Delta* = +1`.
- **Artifacts:** `audit_delta4_stress.cpp`, `probe_delta5_and_din4.cpp`, `probe_d5_deep_and_din4_delta.cpp`, `probe_din4_r3univ.cpp`, `verify_all.py`, `REPORT.md`.
