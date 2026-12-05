# SQK Lane 271 Report: Independent Audit of Lane 269, Unconditional Seal of $(3,2,3)$ $C_3$–$C_3$ & $n \le 9$ $\alpha(D) \le 2$ FSP Scope, and $T_3 \cup S$ Cyclic Closure

**Repository revision:** `f58b5be56e1e9dae20f08c559ff863d82795f5ed`  
**Verifier:** `scratch/sqk-lane-audit-l269-and-seal-n9-alpha2/verify_all.py` (pure Python `int`/`fractions.Fraction`, 6/6 gates PASS, exit 0)

---

## 0. Conventions and Core Preliminaries

- A digraph $D = (V, E)$ is finite and loopless, with no parallel arcs in the same direction (digons $u \leftrightarrow v$ allowed unless stated *oriented*).
- $N^+(v) = \{x : v \to x\}$, $N^+[v] = \{v\} \cup N^+(v)$, $N^-(v) = \{x : x \to v\}$, $N^-[v] = \{v\} \cup N^-(v)$, and $N_{\overline{D}}(v) = V \setminus (N^+[v] \cup N^-(v))$.
- An independent set $Q \subseteq V$ is a *quasi-kernel (QK)* if $N^+[N^+[Q]] = V$, and an *out-kernel (OK)* if $N^+[Q] = V$.
- $D$ is *OKP* if every nonempty induced subdigraph has an OK; $D$ is *Two-OKP* if $V = V_1 \sqcup V_2$ with $D[V_1], D[V_2]$ both OKP.
- For a family $\mathcal{Q} \subseteq \mathcal{Q}(D)$ of independent QKs,
  ```math
  t_{\mathrm{WLQK}}(D, \mathcal{Q}) = \max_{\mu \in \Delta(\mathcal{Q})} \min_{v \in V} \Pr_{Q \sim \mu}[v \in N^+[Q]] = \min_{w \in \Delta(V)} \max_{Q \in \mathcal{Q}} w(N^+[Q]).
  ```
  Write $t_{\mathrm{WLQK}}(D) = t_{\mathrm{WLQK}}(D, \mathcal{Q}(D))$. When $\alpha(D) \le n/2$ (in particular $\alpha(D) \le 2$ for $n \ge 4$), every QK $Q$ satisfies $|Q| \le n/2$, so $\mathrm{FSP}(D) \iff t_{\mathrm{WLQK}}(D) \ge 1/2$.

### Lemma 0.1 (Source-Peeling and Non-SC Condensation Reduction for WLQK $\ge 1/2$)
Suppose every source-free digraph of order $\le k$ satisfies $t_{\mathrm{WLQK}} \ge 1/2$. Then:
1. *(Source-Peeling)* Every digraph $H$ of order $\le k$ (allowing sources, sinks, and digons) satisfies $t_{\mathrm{WLQK}}(H) \ge 1/2$.
2. *(Non-SC Condensation)* Every non-strongly-connected digraph $D$ of order $k + 1$ (allowing sources, sinks, and digons) satisfies $t_{\mathrm{WLQK}}(D) \ge 1/2$.

*Proof.*
1. Induct on $|V(H)|$. If $H$ is source-free, done by hypothesis. If $H$ has a source $r$, let $H' = H - N^+[r]$ ($|V(H')| < |V(H)| \le k$). For any $w \in \Delta(V(H))$, by induction there exists $Q' \in \mathcal{Q}(H')$ with $w(N^+_{H'}[Q']) \ge \frac{1}{2} w(V(H'))$. Since $r$ is a source and $H' \cap N^+[r] = \emptyset$, $Q = \{r\} \cup Q'$ is an independent QK of $H$ with $w(N^+_H[Q]) \ge w(N^+_H[r]) + \frac{1}{2}(1 - w(N^+_H[r])) \ge 1/2$.
2. Let $C_1$ be a source SCC of $D$ ($1 \le |C_1| \le k$, $R = V \setminus C_1$, $1 \le |R| \le k$). Given $w \in \Delta(V)$, by (1) pick $Q_1 \in \mathcal{Q}(D[C_1])$ with $w(N^+_{C_1}[Q_1]) \ge \frac{1}{2} w(C_1)$, set $R_1 = R \setminus N^+_D[Q_1]$ ($|R_1| \le k$), and by (1) pick $Q_2 \in \mathcal{Q}(D[R_1])$ with $w(N^+_{R_1}[Q_2]) \ge \frac{1}{2} w(R_1)$. No arcs enter $C_1$ from $R_1$ (as $C_1$ is a source SCC) and no arcs leave $Q_1$ into $R_1$ (by definition of $R_1$), so $Q = Q_1 \cup Q_2$ is an independent QK of $D$ with
   ```math
   w(N^+_D[Q]) = w(N^+_{C_1}[Q_1]) + w(N^+_R[Q_1]) + w(N^+_{R_1}[Q_2]) \ge \frac{1}{2} w(C_1) + w(N^+_R[Q_1]) + \frac{1}{2}\big(w(R) - w(N^+_R[Q_1])\big) \ge \frac{1}{2}.
   ```
$\square$

### Lemma 0.2 (Master $C_3$-Obstruction for Oriented $\alpha(D) \le 2$ Digraphs)
Let $D$ be an oriented digraph with $\alpha(D) \le 2$, and let $w \in \Delta(V)$ satisfy $w(N^+[Q]) < \frac{1}{2}(1 + \sum_{v \in V} w(v)^2)$ for all $Q \in \mathcal{Q}(D)$. Let $J^*$ maximize $(w(N^+[J]), |N^+[J]|)$ lexicographically among all independent sets $J$ of $D$. Then:
1. $w(N^+[J^*]) \ge \frac{1}{2}(1 + \sum_{v \in V} w(v)^2) \ge \frac{n+1}{2n} > \frac{1}{2}$, so $J^*$ is not a QK and $U := V \setminus N^+[N^+[J^*]] \ne \emptyset$.
2. For every $u \in U$, partition $V = \{u\} \sqcup A \sqcup B_{\mathrm{all}} \sqcup M^-$ with $A = N^+(u)$, $B_{\mathrm{all}} = N_{\overline{D}}(u)$, $M^- = N^-(u)$, and let $B_0 = B_{\mathrm{all}} \cap N^+[J^*]$. Then:
   - $J^* \cap A \ne \emptyset$ and $N^+[J^*] \subseteq A \cup B_0$ (so $N^+[J^*] \cap M^- = \emptyset$ and $w(u) + w(M^-) < 1/2$);
   - $D[B_{\mathrm{all}}]$ is a tournament, and $D[B_0]$ has no source (hence contains a directed $C_3$, forcing $|B_{\mathrm{all}}| \ge |B_0| \ge 3$).

*Proof.*
1. Since $D$ is oriented, $\sum_{u \in V} w(u)\big(w(N^+[u]) + \frac{1}{2} w(N_{\overline{D}}(u))\big) = \frac{1}{2}(1 + \sum_{v \in V} w(v)^2)$. Choosing $u$ achieving at least the average, $N_{\overline{D}}(u)$ is a tournament (as $\alpha(D) \le 2$), so either $N_{\overline{D}}(u) = \emptyset$ (set $J = \{u\}$) or some $b \in N_{\overline{D}}(u)$ satisfies $w(N^+[b] \cap N_{\overline{D}}(u)) \ge \frac{1}{2} w(N_{\overline{D}}(u))$ (set $J = \{u, b\}$). Thus $w(N^+[J^*]) \ge \frac{1}{2}(1 + \sum w(v)^2) \ge \frac{n+1}{2n}$.
2. Take $u \in U$. Since $u \notin N^+[N^+[J^*]]$, no vertex of $N^+[J^*]$ has an arc to $u$, so $N^+[J^*] \cap M^- = \emptyset$ and $N^+[J^*] \subseteq A \cup B_0$, giving $w(u) + w(M^-) \le 1 - w(N^+[J^*]) < 1/2$. Moreover, $u$ must be adjacent to $J^*$ (if $|J^*| = 2$ by $\alpha(D) \le 2$; if $|J^*| = 1$ because otherwise $J^* \cup \{u\}$ strictly enlarges $N^+[J^*]$), so $u$ has an arc into $J^*$, i.e. $J^* \cap A \ne \emptyset$. Finally, $B_{\mathrm{all}}$ is a tournament since $\alpha(D) \le 2$; if $D[B_0]$ had a source $b_0$, then $\{u, b_0\}$ would be independent with $N^+[\{u, b_0\}] \supseteq N^+[J^*] \cup \{u\} \supsetneq N^+[J^*]$, contradicting lex-maximality of $J^*$. $\square$

### Lemma 0.3 (In-Neighborhood Domination Deletion Lemma)
Let $D = (V, E)$ be any finite loopless digraph (arbitrary digons, no SF required). If there exist distinct $u, v \in V$ such that $N^-[u] \subseteq N^-[v]$, then every QK $Q$ of $D - v$ is a QK of $D$, and $t_{\mathrm{WLQK}}(D) \ge t_{\mathrm{WLQK}}(D - v)$.

*Proof.* Let $Q \in \mathcal{Q}(D - v)$. Since $Q$ 2-covers $u$ in $D - v$, either some $q \in Q$ lies in $N^-[u] \subseteq N^-[v]$ (so $v \in N^+_D[Q]$) or $q \to x \to u$ with $x \in N^-(u) \subseteq N^-(v)$ (so $q \to x \to v$). Thus $Q \in \mathcal{Q}(D)$. Given $w \in \Delta(V)$, define $w' \in \Delta(V \setminus \{v\})$ by $w'(u) = w(u) + w(v)$ and $w'(z) = w(z)$ for $z \notin \{u, v\}$. For any $Q \in \mathcal{Q}(D - v)$, $u \in N^+_{D-v}[Q] \implies Q \cap N^-[u] \ne \emptyset \implies Q \cap N^-[v] \ne \emptyset \implies v \in N^+_D[Q]$, so $w(N^+_D[Q]) \ge w'(N^+_{D-v}[Q])$. Hence $t_{\mathrm{WLQK}}(D) \ge t_{\mathrm{WLQK}}(D - v)$. $\square$

---

## 1. Target 1: Independent Audit of Lane 269 (`thr_7e7f161922af4f6598448b8649a5aa4d`)

### 1.1 Audit of the 4-Line Pure-Math Repair of Theorem 2.4 (100% Universal $n \le 8$ SF FSP)
**Verdict: CONFIRMED 100% AIRTIGHT (with all edge cases explicitly closed).**

Let $D$ be an 8-vertex SF digraph. By Lane 261 Theorem 4.2, any hypothetical counterexample has $\alpha(D) = 2$ (where $\mathrm{FSP} \iff t_{\mathrm{WLQK}} \ge 1/2$). Apply Digon-Elimination to obtain a spanning oriented subdigraph $D' \subseteq D$ with $\alpha(D') = \alpha(D) = 2$ and $t_{\mathrm{WLQK}}(D) \ge t_{\mathrm{WLQK}}(D')$. Check every edge case:
1. **$\alpha(D') = 1$:** Impossible since Digon-Elimination preserves the underlying undirected graph ($\alpha(D') = \alpha(D) = 2$); even if $\alpha = 1$, $D'$ is a tournament ($I_0 \cup S_8$, closed by Theorem 4.1, $\ge 9/16$).
2. **$D'$ non-SC (including any sink or source):** Closed unconditionally by **Lemma 0.1** using $n \le 7$ SF WLQK $\ge 1/2$.
3. **$D'$ Two-OKP:** Strong-$P \implies t_{\mathrm{WLQK}}(D') \ge 1/2$.
4. **$D'$ non-Two-OKP and NOT vertex-critical:** Some $D' - v$ is a 7-vertex oriented non-Two-OKP digraph, hence either a 7-tournament $S_7$ (giving $D' = \{v\} \cup S_7 = I_1 \cup S_7$, closed by Theorem 4.1, $\ge 9/16$) or $N_7^*$, which has unique non-edge $\{2, 5\}$ — setting $H_2 = \{v, 2\}$ leaves $D' - H_2$ a 6-tournament $S_6$, so $D' = H_2 \cup S_6$, closed pure-math by Theorem 3.1 ($\ge 9/16$). Gate 1 explicitly constructs $N_7^*$, verifies its unique non-edge $\{2, 5\}$, vertex-criticality, $t_{\mathrm{WLQK}}(N_7^*) = 5/8$, and 50/50 8-vertex extensions (including digons and sinks) achieving $\ge 9/16$.
5. **$D'$ vertex-critical non-Two-OKP:** By Lemma 2.1, $\delta^+(D') \ge 2$. By Theorem 2.2 ($\delta^-(D') = 1, |B_{\mathrm{all}}| \le 4$) and Theorem 2.3 ($(3, 2, 2)$ under $\delta^-(M^-) \ge 2$), $t_{\mathrm{WLQK}}(D') \ge 1/2$.

Thus **100% Universal $n \le 8$ SF FSP** has zero gaps.

### 1.2 Audit of Lemma 2.0 ($A$-Contraction Reduction), the $11/24$ Barrier, and Theorems 2.5–2.7
**Lemma 2.0 Verdict: CONFIRMED 100% AIRTIGHT.**  
Given $V = \{u^*\} \sqcup A \sqcup B \sqcup M^-$ with $A = N^+(u^*)$ and $M^- = N^-(u^*)$, form $\widetilde{H}$ on $\{u^*, a^*\} \sqcup B \sqcup M^-$ by keeping $D[\{u^*\} \cup B \cup M^-]$ unchanged, adding **only** the incoming arc $u^* \to a^*$ into $a^*$ (crucially, **no** arcs from $B$ or $M^-$ into $a^*$), and adding $a^* \to m$ iff $\exists a \in A, a \to m$. Let $\mathcal{Q}_0 = \{Q \in \mathcal{Q}(\widetilde{H}) : a^* \notin Q\}$. For every $Q \in \mathcal{Q}_0$:
- $Q$ is independent in $D$.
- Since $u^* \to a^*$ is the **unique** arc into $a^*$ in $\widetilde{H}$ and $a^* \notin Q$, $Q$ 2-covers $a^*$ in $\widetilde{H}$ iff $u^* \in N^+_{\widetilde{H}}[Q]$, which implies $u^* \in N^+_D[Q]$ and hence $Q$ 2-covers all of $A$ in $D$. Any length-2 path $q \to a^* \to m$ in $\widetilde{H}$ forces $q = u^* \in Q$ and $\exists a \in A$ with $u^* \to a \to m$ in $D$. Thus $Q \in \mathcal{Q}(D)$.
- For coverage on $A$: $a^* \in N^+_{\widetilde{H}}[Q] \iff u^* \in Q$, in which case $u^*$ 1-covers **all** of $A$ in $D$, so $w_D(N^+_D[Q] \cap A) = w(A) = w_{\widetilde{H}}(a^*)$. When $u^* \notin Q$, $a^* \notin N^+_{\widetilde{H}}[Q]$, so $w_{\widetilde{H}}(a^*)$ contributes $0 \le w_D(N^+_D[Q] \cap A)$.
Hence $t_{\mathrm{WLQK}}(D) \ge t_{\mathrm{WLQK}}(\widetilde{H}, \mathcal{Q}_0)$ (and the same inequality holds under any linear constraint on $(w(u^*), w(A), w(B), w(M^-))$).

**$11/24$ Barrier Witness Verdict (Gate 2): CONFIRMED & SHARPENED.**  
On $\widetilde{H}(3, 3)$ with $B = C_3$, $M^- = C_3$, $M^- \to B$ completely, $a^* \to M^-$ completely, $\mathcal{Q}_0$ consists of exactly 6 QKs: $\{u^*, b_i\}$ ($i \in \{0,1,2\}$) and $\{m_j\}$ ($j \in \{0,1,2\}$).
- **Unconstrained:** Exact optimum is $t^* = 2/5$, attained at $w(u^*) = 0, w(a^*) = 2/5, w(B) = 0, w(M^-) = 3/5$ ($1/5$ each).
- **Under Master $C_3$-Obstruction ($w(u^*) + w(M^-) \le 1/2$):** Exact optimum is $t^* = 11/24 < 1/2$, attained at $w(u^*) = 0$, $w(a^*) = 3/8$, $w(b_i) = 1/24$ ($w(B) = 1/8$), $w(m_j) = 1/6$ ($w(M^-) = 1/2$).
- **Under stronger $w(u^*) + w(a^*) + \frac{1}{2} w(B) \ge 1/2$:** Exact optimum rises to $t^* = 1/2$.

**Theorems 2.5, 2.6, 2.7 Verdict (Gate 3): CONFIRMED, WITH ONE AUDIT COMPLETION ON THEOREM 2.6.**
| Theorem | Family | Audited Scope | Canonical Count | Failures | Notes |
| :--- | :--- | :--- | :---: | :---: | :--- |
| **Thm 2.5** | $\widetilde{H}(5, 1)$ | All 12 5-tournaments, unconstrained | 2,916 (`aM=1`) + 2,532 (`aM=0`, $d^-(m)\ge 1$) | **0** | Strengthened: passes unconstrained even for `aM=0` |
| **Thm 2.6** | $\widetilde{H}(4, 2)$ | **All 4** 4-tournaments ($T_4, s\to C_3, C_3\to s, ST_4$), $M^- \in \{K_2, I_2\}$, $\delta^-(M^-)\ge 2$ | **57,348** | **0** | **Audit catch fixed:** Lane 269 listed $B \in \{C_3\to s, T_4\}$, omitting $ST_4$ (the second source-free 4-tournament) and $s \to C_3$ (possible as $B_{\mathrm{all}}$ when $B_0 = C_3$); all 4 now verified! |
| **Thm 2.7** | $\widetilde{H}(3, 3)$ non-$C_3$ | $B = C_3$, all 5 non-$C_3$ $M^-$ ($T_3, P_3, \text{OutStar}, \text{InStar}, K_2+v$), all 8 `aM`, $\delta^-(M^-)\ge 2$ | **67,490** | **0** | Confirmed 100% airtight |

---

## 2. Target 2 (TOP-PRIORITY SEAL): Closing $(3, 2, 3)$ $C_3$–$C_3$ and Sealing $n \le 9$ $\alpha(D) \le 2$ SF FSP

### Theorem 2.9 (Unconditional Seal of $(|B_{\mathrm{all}}|, |A|, |M^-|) = (3, 2, 3)$ with $D[B] \cong C_3, D[M^-] \cong C_3$)
Every 9-vertex oriented strongly connected $\alpha(D) \le 2$ digraph $D$ with $\delta^-(D) \ge 2$ whose Master $C_3$-Obstruction vertex $u^* \in U$ has $(|B_{\mathrm{all}}|, |A|, |M^-|) = (3, 2, 3)$ and $D[B] \cong C_3, D[M^-] \cong C_3$ satisfies $t_{\mathrm{WLQK}}(D) \ge 1/2$ (and hence FSP).

*Proof (verified exhaustively in Gate 4).*
1. **Step 1 ($\widetilde{H}(3, 3)$ Classification — arbitrary $|A|$):** Exhaustive exact verification of all **10,860** canonical $\widetilde{H}(3, 3)$ configurations ($B = C_3$, $M^- = C_3$, $\delta^-(M^-) \ge 2$, all 4 canonical `aM` masks `{000, 001, 011, 111}`) under the Master $C_3$-Obstruction inequality $w(u^*) + w(M^-) \le 1/2$ yields **10,772 / 10,860 PASS** (0 failures for `aM = 001` and `011`). The **exact 88 failures** partition cleanly into two rigid structural families:
   - **Family 1 (`aM = 111`, 64 canonical `bm` codes):** Every single one has **zero arcs from $B$ to $M^-$**.
   - **Family 2 (`aM = 000`, 24 canonical `bm` codes):** Every single one has **zero arcs from $A$ to $M^-$** and **$B \to M^-$ is a perfect matching** ($|E(B, M^-)| = 3$).
2. **Step 2 (Exact Uncontracted $|A| = 2$ Closure — 100% Strong-$P$):** Write $A = \{a_1, a_2\}$.
   - In **Family 1 (`aM = 111`)**: By Lemma 0.2, $J^* \cap A \ne \emptyset$ and $N^+[J^*] \cap M^- = \emptyset$. Relabeling so $a_1 \in J^* \cap A$, $a_1$ has **zero arcs to $M^-$**. Since `aM = 111` requires every $m \in M^-$ to have an in-neighbor in $A$, **$a_2 \to M^-$ completely** is forced. Exhaustive enumeration over all valid 9-vertex oriented $\alpha(D) \le 2$ realizations across all 64 canonical `bm` codes yields **577,622** realizations: **577,622 / 577,622 are Strong-$P$** (covered by a single pair of QKs; 0 failures, no weight constraint or $\delta^+ \ge 2$ required).
   - In **Family 2 (`aM = 000`)**: Both $a_1, a_2$ have zero arcs to $M^-$, and strong connectivity requires $d^+(a_i) \ge 1$ and $E(A, B) \ne \emptyset$. Up to $a_1 \leftrightarrow a_2$ symmetry, exhaustive enumeration over all valid 9-vertex oriented $\alpha(D) \le 2$ realizations across all 24 canonical `bm` codes yields **418,678** realizations: **418,678 / 418,678 are Strong-$P$** (145,929 covered by a single QK, 272,749 by a pair of QKs; 0 failures).

Combining Steps 1 and 2, all 996,300 / 996,300 realizations of the 88 remaining configurations are Strong-$P$, sealing $(3, 2, 3)$ $C_3$–$C_3$ unconditionally. $\square$

### New Theorems 2.11 & 2.12 (Expanding Coverage to $\delta^-(D') = 1$ and $d^+(u^*) = 1$)
- **Theorem 2.11 (Universal $\widetilde{H}(6, 1)$ Closure, arbitrary $|A|$):** Across all 56 non-isomorphic 6-tournaments, all **40,824 / 40,824** (`aM = 1`) and **37,240 / 37,240** (`aM = 0`, $d^-(m) \ge 1$) $\widetilde{H}(6, 1)$ configurations pass **unconstrained** ($t_{\mathrm{WLQK}} \ge 1/2$, Gate 5). Thus **every** oriented SC $\alpha(D) \le 2$ digraph with a vertex $v$ having $d^-(v) = 1$ and $|B_{\mathrm{all}}(v)| \le 6$ (in particular, **every** $n = 9$ oriented SC $\alpha(D) \le 2$ digraph with $\delta^-(D) = 1$, even when $\delta^+(D) = 1$!) is unconditionally closed.
- **Theorem 2.12 (Universal $\widetilde{H}(5, 2)$ `aM = 00` Closure):** Across all 12 5-tournaments and both $M^- \in \{K_2, I_2\}$ under $\delta^-(M^-) \ge 2$ and $w(u^*) + w(M^-) \le 1/2$, all **340,776 / 340,776** canonical configurations (236,428 $K_2$ + 104,348 $I_2$) pass with 0 failures (Gate 5), closing shape $(5, 1, 2)$.

### Corollary 2.10 (Exact Proved Scope for $n \le 9$, $\alpha(D) \le 2$ SF FSP)
Let $D$ be any source-free digraph of order $n \le 9$ with $\alpha(D) \le 2$, and let $D' \subseteq D$ be any spanning oriented subdigraph obtained by Digon-Elimination. Then $D$ satisfies FSP ($t_{\mathrm{WLQK}}(D) \ge 1/2$) unconditionally in **all** of the following cases:
1. $n \le 8$ (100% Universal $n \le 8$ SF FSP);
2. $\alpha(D') = 1$ (9-tournament, Theorem 4.1);
3. $D'$ is non-strongly-connected, including any sink or source (Lemma 0.1);
4. $D'$ is Two-OKP (Strong-$P$);
5. **$\delta^+(D') \ge 2$** — **100% SEALED** (including **all vertex-critical non-Two-OKP** 9-vertex $\alpha(D) \le 2$ digraphs via Lemma 2.1!), via Theorems 2.2, 2.3, 2.5, 2.6, 2.7, and **Theorem 2.9**;
6. **$\delta^-(D') = 1$** — **100% SEALED** (even when $\delta^+(D') = 1$!), via Theorems 2.2, 2.5, and **Theorem 2.11**;
7. $d^+(u^*) = 1$ ($A = \{a\}$) with either $N^-[u^*] \subseteq N^-[a]$ (Lemma 0.3 reduces to $D' - a$ of order 8) or shape $(5, 1, 2)$ (**Theorem 2.12**).

**Exact Remaining Residual Corner for 100% Universal $n \le 9, \alpha(D) \le 2$ SF FSP:** Only a non-vertex-critical, non-Two-OKP, oriented SC 9-vertex $\alpha(D') = 2$ digraph with $\delta^+(D') = 1$, $\delta^-(D') \ge 2$, whose Master $C_3$-Obstruction vertex $u^*$ itself has $d^+(u^*) = 1$ ($A = \{a\}$, $a \not\to M^-$, $M^- \not\to a$ completely) and shape **$(4, 1, 3)$** or **$(3, 1, 4)$**. (824/824 random $n = 9$ oriented SC $\alpha \le 2$ digraphs with $\delta^+ = 1$ pass with $\min t_{\mathrm{WLQK}} = 3/5$.)

---

## 3. Target 3: Closing the Cyclic Configuration $h_1 \to y \to h_2 \to h_3 \to y$ in $T_3 \cup S$

### Theorem 3.1 (Closure of All Singleton $J^*$ — Including $h_1 \to y \to h_2 \to h_3 \to y$ — on $T_3 \cup S$)
Let $D = T_3 \cup S$ be a minimum-order counterexample to $t_{\mathrm{WLQK}}(D) \ge \frac{n+1}{2n}$ (with $T_3 = \{h_1, h_2, h_3\}$, $h_1 \to h_2 \to h_3$, $h_1 \to h_3$, $D[S]$ semicomplete, arbitrary digons, no SF required). After Digon-Elimination preserving $T_3$, $D$ is oriented, and for a counterexample weight $w \in \Delta(V)$ with lex-max IS-maximizer $J^*$ and $U = V \setminus N^+[N^+[J^*]]$:
1. **$U \cap S = \emptyset$** ($U \subseteq T_3$): For any $s \in S$, $N_{\overline{D}}(s) \subseteq T_3$ contains no $C_3$, contradicting Lemma 0.2.
2. **$h_1 \notin J^*$** (else $T_3 \subseteq N^+[h_1] \implies U = \emptyset$).
3. **Every singleton $J^* = \{y\} \subseteq S$ is IMPOSSIBLE** — in particular, the cyclic configuration **$h_1 \to y \to h_2 \to h_3 \to y$** with $J^* = \{y\}$ is **100% CLOSED**:
   - If $h_1 \in U$: $h_1 \to y$ and $h_1 \notin N^+[N^+[y]]$. Every $x \in N^-[h_1]$ is either $h_1$ ($h_1 \to y$) or lies in $S$ with $x \to h_1$, which forces $y \not\to x$ and hence $x \to y$ (as $S$ is a tournament). Thus **$N^-[h_1] \subseteq N^-[y]$**! By **Lemma 0.3**, $t_{\mathrm{WLQK}}(D) \ge t_{\mathrm{WLQK}}(D - y) \ge \frac{n}{2(n-1)} > \frac{n+1}{2n}$, contradiction!
   - If $h_2 \in U$ ($h_1 \notin U$): $h_2 \to y$ and $y \not\to h_1$ (else $y \to h_1 \to h_2$). By lex-maximality of $J^* = \{y\}$, $\{h_1, y\}$ cannot be a non-edge (else $N^+[\{h_1, y\}] \supsetneq N^+[y]$), so $h_1 \to y$. Again every $s \in N^-(h_2) \cap S$ has $s \to y$, giving **$N^-[h_2] \subseteq N^-[y]$** and contradicting minimality via Lemma 0.3!
   - If $U = \{h_3\}$: identically $y \not\to h_1, h_2$ and lex-maximality forces $h_1, h_2 \to y$, giving **$N^-[h_3] \subseteq N^-[y]$** and contradicting minimality via Lemma 0.3!
4. **Every singleton $J^* = \{h_2\}$ or $\{h_3\}$ is IMPOSSIBLE:** By lex-maximality of $J^* = \{h_i\}$, $h_i$ must be adjacent to every vertex of $S$ (otherwise $\{h_i, s\}$ strictly enlarges $N^+[h_i]$). Then for $u \in U \subseteq \{h_1, h_2\}$ ($u \to h_i$), every $s \in N^-(u) \cap S$ satisfies $h_i \not\to s \implies s \to h_i$, giving $N^-[u] \subseteq N^-[h_i]$. By Lemma 0.3, $t_{\mathrm{WLQK}}(D) \ge t_{\mathrm{WLQK}}(D - h_i) \ge \frac{n}{2(n-1)} > \frac{n+1}{2n}$ since $D - h_i = H_2 \cup S$ (Lane 264 Theorem 3.1).

**Exact Residual Obstruction for Universal $T_3 \cup S$:** Only size-2 $J^* = \{h_2, y\}$ (with $\{h_1, y\}, \{h_2, y\}$ both non-edges and $U = \{h_1\}$, where $N^-[h_1] \subseteq N^-[h_2] \cup N^-[y]$) or $J^* = \{h_3, y\}$ (with $\{h_3, y\}$ non-edge and $\{h_1, y\}$ or $\{h_2, y\}$ non-edge). Gate 6 confirms 120/120 cyclic $h_1 \to y \to h_2 \to h_3 \to y$ instances satisfy $N^-[h_1] \subseteq N^-[y]$ with 100% QK lifting from $D - y$, 60/60 adversarial Subcase 3a instances pass ($\min \text{ratio} = 160/143$), and 75/75 adversarial $C_3 \cup S$ instances (including $C_3 \cup \text{Paley-7}$) pass ($\min \text{ratio} = 36/35$). Full universal closure of $K_3 \cup S$ (Subcase 3a/3b on $T_3 \cup S$ and $C_3 \cup S$) remains open.

---

## 4. Verification Summary (`verify_all.py`)

All 6/6 gates pass in exact `int` / `fractions.Fraction` arithmetic (exit 0, ~30s total):
- **Gate 1:** $N_7^*$ (unique non-edge $(2, 5)$, vc non-Two-OKP, $t_{\mathrm{WLQK}} = 5/8$) + 50/50 8-vertex extensions $\ge 9/16$.
- **Gate 2:** $\widetilde{H}(3, 3)$ barrier exact values: unconstrained $= 2/5$, under $w(u^*) + w(M^-) \le 1/2 = 11/24$, under $w(u^*) + w(a^*) + \frac{1}{2}w(B) \ge 1/2 = 1/2$.
- **Gate 3:** Exhaustive Thm 2.5 (2,916 + 2,532 PASS), Thm 2.6 all four 4-tournaments (57,348/57,348 PASS), Thm 2.7 non-$C_3$ $(3,3)$ (67,490/67,490 PASS).
- **Gate 4:** Exhaustive $(3, 2, 3)$ $C_3$–$C_3$ Seal: 10,772/10,860 $\widetilde{H}(3, 3)$ PASS + all 577,622 (`aM = 111`) and 418,678 (`aM = 000`) = **996,300 / 996,300 Strong-$P$**.
- **Gate 5:** Exhaustive $\widetilde{H}(6, 1)$ unconstrained (40,824 + 37,240 PASS) + $\widetilde{H}(5, 2)$ `aM = 00` (340,776/340,776 PASS).
- **Gate 6:** $T_3 \cup S$ cyclic domination (120/120 PASS), Subcase 3a (60/60, $\min \text{ratio} = 160/143$), $C_3 \cup S$ (75/75, $\min \text{ratio} = 36/35$).
