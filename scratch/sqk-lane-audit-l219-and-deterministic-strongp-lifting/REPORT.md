# SQK Lane 221: Independent Audit of Lane 219 & Deterministic Strong-$P$ Lifting Toolkit

**Workspace directory:** `scratch/sqk-lane-audit-l219-and-deterministic-strongp-lifting/`  
**Scope:** First-principles mathematical audit of Lane 219 (`sc_3301f17cefa2291378899be72d5478cef2583771c4ea8259c6b1f17e7a6c48ee` / `thr_3abc5f735dbf4c76bc4f322f29532151`), expansion of the deterministic (zero-coin, zero-LP) Strong-$P$ lifting toolkit (modular substitution, SCC decomposition, single-vertex deletion, digons/even cycles), and C++17 pure deterministic Strong-$P$ reduction screening on $\Delta^+ \le 2$ and $\Delta^- \le 2$ SC digraphs ($n = 6 \dots 12$). Zero tracked repository or Lean files modified.

---

## Executive Summary

1. **Target 1 — Independent Audit of Lane 219 (`sc_3301f17cefa2291378899be72d5478cef2583771c4ea8259c6b1f17e7a6c48ee`):** **ALL CLAIMS CONFIRMED AIRTIGHT** (with one sharp hypothesis clarification on Theorem C+):
   - **Theorem B+ (Unified $B_1/B_0$ Partition, $L \in \{3, 4, 5\}$ & $L \to L-3$):** Confirmed airtight across all edge cases (including the adversarial $w \not\to p$ co-occurrence witness with $b_1 = c_2 = 1/2$, $p \to w$ existing, $w \to p$ digons, $d^-(w) = 1$, $d^+(p) = 1$, sinks, and non-SC digraphs). In fact, $\beta = 0$ (no $C_2$ splitting) works unconditionally for **all three** base cases $L \in \{3, 4, 5\}$. Verified on **64 exact `Fraction` lifts**.
   - **New JSS Reductions (Theorems C+, A++, D+, E):** All four confirmed airtight, verified on **120 strict exact `Fraction` lifts** (30 each).
     - *Sharpness confirmation on Theorem C+:* Reversing $w \to p$ to $p \to w$ (when $d^-(p) \ge 2$) produces a valid SF digraph $D''$ and lifts cleanly **iff $D''$ has a Theorem C witness** $v \in V(D'') \setminus \{w\}$ with $N^-_{D''}[v] \subseteq (N^-_{D''}[p] \setminus \{w\}) \cap N^\pm_{D''}(w)$. Without such a witness, arc-reversal fails (sharp 4v $\to$ 6v witness with $b_1 = c_2 = 1/2$ forces $p(u_1) = 1 > 1/2$ on every fiberwise lift).
     - *Theorem E bonus:* The unconditional 3-ear deletion ($d^-(w) \ge 2$) also holds cleanly when $p = w$ (a 4-cycle ear $p \to u_1 \to u_2 \to u_3 \to p$).
   - **Deterministic (Zero-Coin) Strong-$P$ Lifting Audit:** Confirmed **100% airtight** across Sink-Deletion, Theorems A/A+/A++, B/B+ ($L = 3, 4, 5, 6$), C/C+, D/D+, and E via explicit strictly-disjoint 1-covering lookup tables. Verified on **150 constructive Strong-$P$ lifts** (0 failures).

2. **Target 2 — Expanded Deterministic Strong-$P$ Lifting Toolkit (Proofs & Sharp Refutations):**
   - **Modular Substitution ($D[v \leftarrow H_v]$):**
     - **REFUTED unconditionally** via the sharp 7v $\to$ 9v witness $C_3[C_3, C_3, \{v\}]$ (3 Strong-$P$ pairs) $\to C_3[C_3, C_3, C_3]$ (**0** Strong-$P$ pairs), even though both base $D$ and module $H_v = C_3$ satisfy Strong-$P$.
     - **PROVED Exact 4-Case Positive Theorem:** $(Q_1, Q_2)$ lifts deterministically whenever (a) $v \notin Q_1 \cup Q_2$, OR (b) $v \in Q_1 \cap N^+_D(Q_2)$, OR (c) $v \in Q_1$ and $Q_2 \cap N^\pm_D(v) = \emptyset$, OR (d) **$H_v$ has a kernel** (unconditional for any $(Q_1, Q_2)$).
   - **SCC Decomposition:**
     - **REFUTED unconditionally** for Sink-SCC / Source-SCC decomposition via a **10-vertex witness** $D_{10} = C_2 \to (P_7 + v)$ (0 Strong-$P$ pairs, while both SCCs $C_2$ and $P_7 + v$ satisfy Strong-$P$) and a **12-vertex witness** $D_{12} = C_2 \to (C_3[C_3, C_3, C_3] + v)$ (0 Strong-$P$ pairs, both SCCs Strong-$P$).
     - **PROVED Positive Deterministic Strong-$P$ Reductions** for **Disconnected Union**, **Sink-Vertex ($|B| = 1$)**, **Sink-Digon ($C_2$)** (verified exhaustively on all 16 arc patterns), and **Sink-$C_3$** (verified exhaustively on all 64 arc patterns).
   - **Single-Vertex Deletion (`Strong-P Unified HB+` & `Common-Blocker 3-Cycle Thm 3.1`):**
     - **PROVED:** If $H = D - k$ is SF, every $Q \in \mathcal{QK}(H)$ hitting $B_k$ 2-reaches $k$ (e.g. $B_k \subseteq N^-_H[A_k]$), and $B_k$ is half-blocked in $H$, then **every** Strong-$P$ pair $(Q_1, Q_2)$ on $H$ lifts deterministically to $D$ (note: $A_k$ does *not* need to be half-blocked!). Verified on 30 constructive lifts + sharp 5v $\to$ 6v witness when $B_k$ is not half-blocked.
   - **Digons & Even Cycles in $\Delta^- \le 2$:**
     - **REFUTED** naive $H = D - \{0, 1\}$ Strong-$P$ lifting (sharp 6v $\Delta^- \le 2$ witness where $H = C_4$ pair $(\{2,4\},\{3,5\})$ has no lift) and black-box 2-branch lifting (QKs from $D_0, D_1$ can overlap on $D_0 \cap D_1$).
     - **PROVED NEW Deterministic Strong-$P$ Digon Deletion Theorem:** If $0 \leftrightarrow 1$ is a digon, $H = D - \{0, 1\}$ is SF, $S_0 = A_0 \cup B_0$ and $S_1 = A_1 \cup B_1$ are half-blocked in $H$, and ($B_0 \perp B_1$ with $B_0 \cap B_1 = \emptyset$, or $B_0 \cup B_1 \subseteq N^-_H[A_0 \cup A_1]$), then every Strong-$P$ pair on $H$ lifts deterministically to $D$. Verified on 25 constructive lifts.

3. **Target 3 — Pure Deterministic Strong-$P$ Reduction Screen ($\Delta^+ \le 2$ & $\Delta^- \le 2$, $n = 6 \dots 12$):**
   - Exhaustively certified the $n \le 4$ base case in Python: **all 2,429 source-free digraphs on $n \le 4$ satisfy Strong-$P$** (0 failures).
   - C++17 screen (`timeout 20s`, $N = 2000/n$): pure deterministic Strong-$P$ reductions (no LPs, no coins) reduce up to **88.4%** ($n=6$) / **34.4%** ($n=12$) of $\Delta^- \le 2$ GenSC and **47.6%** ($n=6$) / **14.9%** ($n=12$) of $\Delta^+ \le 2$ GenSC all the way to $n \le 4$ base cases.
   - Escaper inspection at $n = 6, 7$ pinpoints the single missing deterministic Strong-$P$ reduction: **strictly 2-out-regular ($|B_k| = 2$ non-half-blocked) / girth-$\ge 4$ deterministic lifting**.

---

## Target 1: Independent First-Principles Audit of Lane 219 (`sc_3301f17cefa2291378899be72d5478cef2583771c4ea8259c6b1f17e7a6c48ee`)

### 1.1 Theorem B+ with Unified $B_1/B_0$ Partition ($L \in \{3, 4, 5\}$ and $L \to L-3$)

**Setup.** Let $D$ be SF with a $(1,1)$-path $p \to u_1 \to \dots \to u_L \to w$ ($p \neq w$, $L \ge 3$, $d^-(u_i) = d^+(u_i) = 1$). Let $D' = (D - \{u_1, \dots, u_L\}) + (p \to w)$. Then $D'$ is SF (since $p \to w \in A(D')$). For any $\mu \in \mathrm{JSS}(D')$, partition $\mathcal{QK}(D')$ into five disjoint events:
- $A$: $p \in Q$ (so $w \notin Q$ since $p \to w \in A(D')$), mass $a = p_\mu(p) \le 1/2$;
- $B_1$: $w \in Q$ and $p \in N^+_{D'}[Q]$, mass $b_1$;
- $B_0$: $w \in Q$ and $p \notin N^+_{D'}[Q]$, mass $b_0$ (with $b_1 + b_0 = p_\mu(w) \le 1/2$);
- $C_1$: $p, w \notin Q$ and $p \in N^+_{D'}[Q]$, mass $c_1$;
- $C_2$: $p, w \notin Q$ and $p \notin N^+_{D'}[Q]$, mass $c_2$.

Because $c_\mu(p) = a + b_1 + c_1 \ge 1/2$ holds **unconditionally** (whether or not $w \to p \in A(D')$), we always have $b_0 + c_2 \le 1/2$.

**Adversarial $w \not\to p$ co-occurrence check:** On $D' = (\{0,1,2,3\}, \{0\to 1, 2\to 0, 3\to 2, 3\to 1, 0\to 3, 1\to 3\})$ with $p = 0, w = 1$, we have $1 \not\to 0$, yet $Q_1 = \{1, 2\} \in B_1$ (since $2 \to 0$) and $Q_2 = \{3\} \in C_2$, giving $b_1 = c_2 = 1/2$ ($b + c_2 = 1 > 1/2$, while $b_0 + c_2 = 1/2 \le 1/2$). Splitting $B = B_1 \sqcup B_0$ completely resolves this edge case.

**Closed-form lifts with $\beta = 0$ on $C_2$ for all $L \in \{3, 4, 5\}$:**
- **$L = 3$:** $A \mapsto \{u_3\}$, $B_1 \mapsto \{u_2\}$ ($x$) / $\{u_1\}$ ($b_1 - x$), $B_0 \mapsto \{u_1\}$, $C_1 \mapsto \{u_2\}$ ($y$) / $\{u_1, u_3\}$ ($c_1 - y$), $C_2 \mapsto \{u_1\}$.
  Constraints: $x \in [L_x, b_1]$, $y \in [L_y, c_1]$, $1/2 - a \le x + y \le 1/2$, where $L_x = \max(0, 1/2 - a - c_1)$ and $L_y = \max(0, a + c_1 - 1/2)$. Since $L_x + L_y = |1/2 - a - c_1| \le 1/2$, $L_x \le b_1$ (as $a + b_1 + c_1 \ge 1/2$), $L_y \le c_1$ (as $a \le 1/2$), and $1/2 - a \le b_1 + c_1$, setting $s = \max(L_x + L_y, 1/2 - a)$, $x = \min(b_1, L_x + s - L_x - L_y)$, $y = s - x$ is always feasible.
- **$L = 4$:** $A \mapsto \{u_2, u_4\}$, $B_1 \mapsto \{u_2\}$ ($x$) / $\{u_1, u_3\}$ ($b_1 - x$), $B_0 \mapsto \{u_1, u_3\}$, $C_1 \mapsto \{u_2, u_4\}$ ($y$) / $\{u_1, u_3\}$ ($c_1 - y$), $C_2 \mapsto \{u_1, u_3\}$.
  Choose $x = \min(b_1, 1/2 - a) \in [0, b_1]$ and $y = (1/2 - a) - x \in [0, c_1]$ (valid since $a \le 1/2 \le a + b_1 + c_1$). Then $p(u_1) = p(u_2) = p(u_3) = 1/2$, $p(u_4) = a + y \le 1/2$, $c(u_1) = 1/2 + a \ge 1/2$, $c(u_2) = c(u_3) = 1$, $c(u_4) = 1 - x \ge 1 - b_1 \ge 1/2$.
- **$L = 5$:** $A \mapsto \{u_2, u_5\}$, $B_1 \mapsto \{u_2, u_4\}$ ($x$) / $\{u_1, u_3\}$ ($b_1 - x$), $B_0 \mapsto \{u_1, u_3\}$, $C_1 \mapsto \{u_2, u_4\}$ ($y_0$) / $\{u_1, u_4\}$ ($y_1$) / $\{u_1, u_3, u_5\}$ ($y_2$), $C_2 \mapsto \{u_1, u_3\}$.
  Choose $y_0 = \max(0, 1/2 - a - b_1, c_1 - 1/2) \in [0, \min(c_1, 1/2 - a)]$ (nonempty since $a + c_1 \le 1$ and $a + b_1 + c_1 \ge 1/2$), $x = 1/2 - a - y_0 \in [0, b_1]$, $y_1 = \min(a, c_1 - y_0)$, $y_2 = c_1 - y_0 - y_1 \le 1/2 - a$. Then $p(u_1) = p(u_2) = 1/2$, $p(u_3) = 1/2 - y_1 \le 1/2$, $p(u_4) = 1/2 - a + y_1 \le 1/2$, $p(u_5) = a + y_2 \le 1/2$, and all $c(u_i) \ge 1/2$.
- **$L \ge 6$ induction:** Contracting $(u_1, u_2, u_3)$ to $p \to u_4$ reduces length $L \to L - 3 \ge 3$ and lifts unconditionally by the $L = 3$ case.

**Verdict:** **AIRTIGHT** (64/64 exact `Fraction` lifts in Suite 1).

### 1.2 Audit of New JSS Reductions (Theorems C+, A++, D+, E)

1. **Theorem C+ (Arc-Reversal $L = 2$ Contraction):**
   - *Hypotheses:* $p \to u_1 \to u_2 \to w$ is a 2-vertex $(1,1)$-path ($p \neq w$), $w \to p \in A(D)$, $d^-_D(p) \ge 2$, and $D'' = (D - \{u_1, u_2\} - (w \to p)) + (p \to w)$ possesses a Theorem C witness $v \in V(D'') \setminus \{w\}$ with $N^-_{D''}[v] \subseteq (N^-_{D''}[p] \setminus \{w\}) \cap N^\pm_{D''}(w)$.
   - *Edge cases checked:* $d^-_{D''}(p) = d^-_D(p) - 1 \ge 1$ (never creates a source); if $p \to w$ already existed in $D$, adding it is idempotent; since $p \to w \in A(D'')$, no $Q \in \mathcal{QK}(D'')$ contains both $p$ and $w$, so restoring $w \to p$ preserves independence and only helps 2-reach. The witness $v$ ensures $a + c_1 \ge c_\mu(v) \ge 1/2$, so $y = 1/2 - a \in [0, c_1]$ lifts $A \mapsto \{u_2\}$, $B \mapsto \{u_1\}$, $C_1 \mapsto \{u_2\}$ ($y$) / $\{u_1\}$ ($c_1 - y$), $C_2 \mapsto \{u_1\}$.
   - *Sharpness:* Without a witness $v$ in $D''$, using $D'' = D'_{\mathrm{adv}}$ ($b_1 = c_2 = 1/2$), every lift of both $Q_1 = \{1, 2\}$ and $Q_2 = \{3\}$ to $D$ is uniquely forced to add $u_1$, giving $p(u_1) = 1 > 1/2$.
   - **Verdict:** **AIRTIGHT** (30/30 strict `Fraction` lifts + sharp refutation in Suite 2).

2. **Theorem A++ (Coupled Peeling Isolated-Bridge):**
   - *Hypotheses:* $u_1 \to u_2$, $W = N^+(u_2) \setminus \{u_1\}$, $Z = \{u_1, u_2\} \cup W$, $S = S_{\mathrm{cov}} \sqcup S_{\mathrm{add}}$ peeled ($N^-_D(S) \subseteq Z \cup S$), $H = D - (Z \cup S)$ nonempty SF, $N^+(u_1) \cup N^-(u_2) \subseteq Z \cup S$ (i.e. no arcs from $u_1$ to $H$ or $H$ to $u_2$), $S_{\mathrm{add}}$ independent and non-adjacent to $u_1$, $S \subseteq N^{\le 2}_{D[Z \cup S]}(u_2)$, $S_{\mathrm{cov}} \subseteq N^+_D(\{u_1\} \cup S_{\mathrm{add}})$, $A_1 = N^-(u_1) \cap V(H) \neq \emptyset$, $B = N^+(S_{\mathrm{add}}) \cap V(H) \subseteq N^-_H[A_1]$, and $A_1 \cup B$ half-blocked in $H$.
   - *Proof:* On $E_1 = \{Q \cap (A_1 \cup B) \neq \emptyset\}$ (mass $e_1 \le 1/2$), lift to $Q \cup \{u_2\}$ (valid since $B \subseteq N^-_H[A_1]$ guarantees 2-reach of $u_1$). On $E_{0,1} = \{Q \cap (A_1 \cup B) = \emptyset, Q \cap N^-_H(A_1) \neq \emptyset\}$, send mass $1/2 - e_1 \in [0, e_{01}]$ to $Q \cup \{u_2\}$ and the rest to $Q \cup \{u_1\} \cup S_{\mathrm{add}}$. On $E_{0,0}$, lift to $Q \cup \{u_1\} \cup S_{\mathrm{add}}$. Then $p(u_1) = p(u_2) = p(s) = 1/2$ for $s \in S_{\mathrm{add}}$, and all coverages are $\ge 1/2$.
   - **Verdict:** **AIRTIGHT** (30/30 strict `Fraction` lifts with $B \neq \emptyset$ in Suite 2).

3. **Theorem D+ (Non-Isolated Bridge with Peeling when $A_1 \perp A_2$):**
   - *Hypotheses:* Same bridge/peeling structure with $A_2 = N^-(u_2) \cap V(H) \neq \emptyset$, $N^+(S_{\mathrm{add}}) \cap V(H) = \emptyset$, $A_1$ half-blocked in $H$, $A_1 \perp A_2$ (forcing $E_{11} = \emptyset$ when $S \neq \emptyset$, since $Q$ alone would fail to 2-reach $S_{\mathrm{add}}$), and either (D1) $u_2 \to^{\le 2} u_1$ in $D[Z]$ with $A_2$ half-blocked in $H$, or (D2) $\exists v \in A_1$ with $N^-_H[v] \subseteq N^\pm_H(a_2)$ for all $a_2 \in A_2$.
   - *Proof:* $E_{10} \mapsto Q \cup \{u_2\}$, $E_{01} \mapsto Q \cup \{u_1\} \cup S_{\mathrm{add}}$, and $t = 1/2 - p_{10}$ from $E_{00}$ (D1) or $E_{00,1}$ (D2) goes to $Q \cup \{u_2\}$ with the remainder to $Q \cup \{u_1\} \cup S_{\mathrm{add}}$.
   - **Verdict:** **AIRTIGHT** (30/30 strict `Fraction` lifts: 15 D1+, 15 D2+ in Suite 2).

4. **Theorem E (Unconditional 3-Ear Deletion when $d^-(w) \ge 2$):**
   - *Hypotheses:* $p \to u_1 \to u_2 \to u_3 \to w$ is a 3-vertex $(1,1)$-path ($p \neq w$ OR $p = w$) and $d^-_D(w) \ge 2$. Let $H = D - \{u_1, u_2, u_3\}$ (SF since $d^-_H(w) = d^-_D(w) - 1 \ge 1$).
   - *Proof:* Partition $\mathcal{QK}(H)$ into $E_{p,w}$ ($a_w$), $E_{p,\bar w}$ ($a_0$), $E_{1,w}$ ($b_1$), $E_{1,\bar w}$ ($c_1$), $E_{0,w}$ ($b_0$), $E_{0,\bar w}$ ($c_2$). Lift $E_{p,w} \mapsto \{u_2\}$, $E_{p,\bar w} \mapsto \{u_3\}$, $E_{1,w} \mapsto \{u_2\}$ ($x_1$) / $\{u_1\}$ ($b_1 - x_1$), $E_{1,\bar w} \mapsto \{u_2\}$ ($y_1$) / $\{u_1, u_3\}$ ($c_1 - y_1$), $E_{0,w}, E_{0,\bar w} \mapsto \{u_1\}$. Setting $L_x = \max(0, 1/2 - a - c_1)$, $L_y = \max(0, a_0 + c_1 - 1/2)$ satisfies $L_x + L_y \le 1/2 - a_w$ (since $a_0 + a_w = a$ and $a + c_1 \le 1$), so $s = \max(L_x + L_y, 1/2 - a) \le 1/2 - a_w$ is always feasible—including when $p = w$ ($a_0 = b_1 = b_0 = 0$).
   - **Verdict:** **AIRTIGHT** (30/30 strict `Fraction` lifts, incl. 6 with $p = w$, in Suite 2).

### 1.3 Audit of Deterministic (Zero-Coin) Strong-$P$ Lifting

Every reduction in Lane 219 lifts a Strong-$P$ pair $(Q_1', Q_2')$ deterministically to a **strictly disjoint** 1-covering QK pair $(Q_1, Q_2)$ without coins or LPs:
- **Sink-Deletion:** If $Q_1'$ hits $N^-(s)$, keep $Q_1'$, add $s$ to $Q_2'$ iff $Q_2'$ fails to 2-reach $s$; if neither hits $N^-(s)$, one 2-reaches $s$ (keep it) and add $s$ to the other.
- **A / A+ / A++:** Since $A_1 \cup B$ is half-blocked, at most one of $Q_1', Q_2'$ hits it; if one does (or else the one hitting $N^-_H(a^*)$), add $\{u_2\}$ to it and $\{u_1\} \cup S_{\mathrm{add}}$ to the other.
- **B+ ($L = 3, 4, 5$ and $L \to L-3$):** Only 9 unordered event pairs from $\{A, B_1, B_0, C_1, C_2\}$ can occur for a Strong-$P$ pair (since $a \le 1/2$, $b_1 + b_0 \le 1/2$, $a + b_1 + c_1 \ge 1/2$). All 9 pairs have explicit strictly disjoint 1-covering lifts (e.g., for $L = 3$: $(B_1, C_1) \mapsto (\{u_1\}, \{u_2\})$, $(B_1, C_2) \mapsto (\{u_2\}, \{u_1\})$, $(C_1, C_1) \mapsto (\{u_2\}, \{u_1, u_3\})$).
- **C & C+:** Only 6 unordered pairs from $\{A, B, C_1, C_2\}$ occur (witness $v$ forces at least one in $A \cup C_1$); assign $\{u_2\}$ to the $A$/$C_1$ side and $\{u_1\}$ to the other.
- **D & D+:** In D1, $E_{11}$ pairs only with $E_{00}$ (lift $(Q_1', Q_2' \cup \{u_2\})$); all other pairs assign $\{u_2\}$ to one side and $\{u_1\} \cup S_{\mathrm{add}}$ to the other. In D2, the side 1-covering $v \in A_1$ misses $A_2$ and 2-reaches $u_1$, lifting cleanly against every possible type of the other side.
- **E:** All 11 valid unordered pairs from $\{E_{p,w}, E_{p,\bar w}, E_{1,w}, E_{1,\bar w}, E_{0,w}, E_{0,\bar w}\}$ have explicit strictly disjoint 1-covering lifts.

**Verdict:** **AIRTIGHT** (150/150 constructive lifts verified in Suite 3).

---

## Target 2: Expanded Deterministic Strong-$P$ Lifting Toolkit

### 2.1 Modular Substitution ($D^* = D[v \leftarrow H_v]$)

**Refutation of Unconditional Strong-$P$ Lifting (Sharp 7v $\to$ 9v Witness):**
- Let $D_7 = C_3[C_3, C_3, \{v\}]$ (7 vertices: two $C_3$ modules $H_0, H_1$ and singleton $\{v\}$, with $H_0 \to H_1 \to \{v\} \to H_0$). $D_7$ has 3 Strong-$P$ pairs (e.g. $Q_1 = \{v\}, Q_2 = \{a_0\} \subseteq H_0$).
- Blow up $v$ into $H_v = C_3$ (which satisfies Strong-$P$) to form $D_9 = C_3[C_3, C_3, C_3]$ (9 vertices, 4-regular oriented SC). Every independent set of $D_9$ has size $\le 1$ (lies inside a single $H_i$ and is an independent set of $C_3$). For any two distinct vertices $x, y$: if $x, y \in H_i$, $H_{i+2}$ is completely uncovered; if $x \in H_0, y \in H_1$, $N^+_{D_9}[x] \cup N^+_{D_9}[y]$ misses the in-neighbor of $x$ in $H_0$. Thus **$D_9$ has 0 Strong-$P$ pairs**.

**Theorem 2.1 (Exact 4-Case Modular Substitution Strong-$P$ Lift):** Let $(Q_1, Q_2)$ be a Strong-$P$ pair on $D$, and $D^* = D[v \leftarrow H_v]$. Then $(Q_1, Q_2)$ lifts deterministically to a Strong-$P$ pair on $D^*$ if any of the following holds:
1. $v \notin Q_1 \cup Q_2$: $(Q_1, Q_2)$ is already a Strong-$P$ pair on $D^*$ for any nonempty $H_v$.
2. $v \in Q_1$ and $v \in N^+_D(Q_2)$: replace $v$ in $Q_1$ by any QK $R_1$ of $H_v$; $Q_2$ already 1-covers $H_v$.
3. $v \in Q_1$ and $Q_2 \cap N^\pm_D(v) = \emptyset$: replace $v$ in $Q_1$ by $R_1$ and add $R_2$ to $Q_2$, where $(R_1, R_2)$ is a Strong-$P$ pair of $H_v$.
4. **$H_v$ has a kernel $K_v$:** replace $v$ by $K_v$ unconditionally (works for every $(Q_1, Q_2)$ on $D$, e.g. any 2-vertex twin module!).

### 2.2 SCC Decomposition

**Refutation of Unconditional Sink-SCC / Source-SCC Strong-$P$ Lifting (10v & 12v Witnesses):**
- **10-vertex witness $D_{10} = C_2 \to (P_7 + v)$:** Let $P_7$ be the 7-vertex Paley tournament (0 Strong-$P$ pairs, since every QK is a singleton covering 4 vertices, and any two singletons leave $\ge 1$ vertex uncovered). Add $v = 7$ with $\{4,5,6\} \to 7$ and $7 \to \{0,1,2,3\}$ to form the 8-vertex SC digraph $B_8 = P_7 + v$, which **has Strong-$P$** (e.g. $\{7\}$ and $\{4\}$). Attach source SCC $C_2 = \{8 \leftrightarrow 9\}$ with arcs $8 \to 7, 9 \to 7$. In $D_{10}$, every QK must contain $8$ or $9$, hence 1-covers $7$ and cannot contain $7$; thus any Strong-$P$ pair restricted to $P_7$ would have to 1-cover $P_7$ with two disjoint independent sets of $P_7$ (each of size $\le 1$), impossible! Hence **$D_{10}$ has 0 Strong-$P$ pairs**, even though both SCCs ($C_2$ and $B_8$) satisfy Strong-$P$.
- **12-vertex witness $D_{12} = C_2 \to (C_3[C_3, C_3, C_3] + v)$:** Same construction using $D_9$ instead of $P_7$ (0 Strong-$P$ pairs, both SCCs Strong-$P$).

**Theorem 2.2 (Positive SCC Strong-$P$ Reductions):** Deterministic Strong-$P$ lifting holds unconditionally for:
- **Disconnected union** $D_1 \sqcup D_2$: $(Q_{1,1} \cup Q_{1,2}, Q_{2,1} \cup Q_{2,2})$.
- **Sink-Vertex ($|B| = 1$)**, **Sink-Digon ($B = C_2$)**, and **Sink-$C_3$ ($B = C_3$):** Every Strong-$P$ pair $(Q_1, Q_2)$ on $H = D - B$ extends deterministically to $D$ (verified exhaustively across all 16 arc patterns for Sink-$C_2$ and all 64 arc patterns for Sink-$C_3$ in Suite 4).

### 2.3 Single-Vertex Deletion (`Strong-P Unified HB+` & `Common-Blocker 3-Cycle Thm 3.1`)

**Theorem 2.3 (Deterministic Strong-$P$ Single-Vertex Deletion):** Let $H = D - k$ be SF with Strong-$P$ pair $(Q_1, Q_2)$, $A_k = N^-_D(k) \neq \emptyset$, $B_k = N^+_D(k)$. Suppose:
1. Every $Q \in \mathcal{QK}(H)$ with $Q \cap B_k \neq \emptyset$ 2-reaches $k$ (sufficient condition: $B_k \subseteq N^-_H[A_k]$); and
2. $B_k$ is half-blocked in $H$ (i.e., at most one of $Q_1, Q_2$ hits $B_k$; sufficient condition: $|B_k| \le 1$, or $\exists c \in V(H)$ with $B_k \cap N^-_H[c] = \emptyset$ and $N^-_H[c] \subseteq N^\pm_H(b)$ for all $b \in B_k$).

Then $(Q_1, Q_2)$ lifts deterministically to a Strong-$P$ pair on $D$:
- If $Q_1 \cap A_k \neq \emptyset$: keep $Q_1$ (already 1-covers $k$); keep $Q_2$ if it 2-reaches $k$, else $Q_2 \cup \{k\}$ (independent since $Q_2$ not 2-reaching $k \implies Q_2 \cap (A_k \cup B_k) = \emptyset$). Symmetric if $Q_2 \cap A_k \neq \emptyset$.
- If $Q_1 \cap A_k = Q_2 \cap A_k = \emptyset$: at least one 2-reaches $k$ (since $a^* \in A_k$ is 1-covered by $Q_1$ or $Q_2$). If only one does, add $k$ to the other. If both 2-reach $k$, half-blocked $B_k$ guarantees at least one misses $B_k$; add $k$ to that one.

*Note:* $A_k$ does **not** need to be half-blocked (if both $Q_1, Q_2$ hit $A_k$, $(Q_1, Q_2)$ is already a Strong-$P$ pair on $D$).  
*Sharpness:* If $B_k$ is not half-blocked, $H_5 = \{0\to 1, 0\to 2, 1\to 2, 2\to 3, 3\to 4, 4\to 0\}$ with $Q_1 = \{0, 3\}, Q_2 = \{1, 4\}$, $A_k = \{2\}$, $B_k = \{0, 1\} \subseteq N^-_H(2)$ has neither $Q_1$ nor $Q_2$ able to add $k$ or 1-cover $k$.

### 2.4 Digons & Even Cycles in $\Delta^- \le 2$

- **Sharp Refutation of Naive Digon Deletion:** On the 6-vertex $\Delta^- \le 2$ digraph $D_6$ with digon $0 \leftrightarrow 1$, $H = C_4$ ($2\to 3\to 4\to 5\to 2$), and arcs $0 \to \{2, 3\}, 1 \to \{4, 5\}$, the Strong-$P$ pair $(\{2, 4\}, \{3, 5\})$ on $H$ has **no** lift to $D_6$ (both $0$ and $1$ are adjacent to both $Q_1$ and $Q_2$). Similarly, black-box 2-branch lifting from $D_0 = D - N^+[A_0]$ and $D_1 = D - N^+[A_1]$ fails disjointness when $Q_0 \cap Q_1 \neq \emptyset$ on $D_0 \cap D_1$.
- **Theorem 2.4 (Deterministic Strong-$P$ Digon Deletion):** Let $d_0 \leftrightarrow d_1$ be a digon with $H = D - \{d_0, d_1\}$ SF, $A_i = N^-_D(d_i) \cap V(H)$, $B_i = N^+_D(d_i) \cap V(H)$, $S_i = A_i \cup B_i$. If $S_0$ and $S_1$ are half-blocked in $H$, and every $Q \in \mathcal{QK}(H)$ hitting both $B_0$ and $B_1$ 2-reaches $\{d_0, d_1\}$ (e.g., $B_0 \cap B_1 = \emptyset$ and $B_0 \perp B_1$, or $B_0 \cup B_1 \subseteq N^-_H[A_0 \cup A_1]$), then every Strong-$P$ pair $(Q_1, Q_2)$ on $H$ lifts deterministically to $D$ (verified on 25 constructive lifts in Suite 4).

---

## Target 3: Pure Deterministic Strong-$P$ Reduction Screen ($\Delta^+ \le 2$ & $\Delta^- \le 2$)

We exhaustively certified in Python (`verify_all.py`, Suite 5) that **all 2,429 source-free digraphs on $n \le 4$ satisfy Strong-$P$** (0 failures), and ran `screen_strongp_det.cpp` (`g++ -O3 -std=c++17`, `timeout 20s`, $N = 2000$ random Hamiltonian-based SC digraphs per $n$) using **only** deterministic Strong-$P$ reductions (Disconnected, Sink, Sink-$C_2$, Sink-$C_3$, `SVD_HB+`, `ThmA/A+/A++`, `ThmB+`, `ThmC/C+`, `ThmD/D+`, `ThmE`, `DigonDel`, `TwinMod`), with greedy reduction and bounded backtracking (budget 24, up to 4 candidates/node):

| Class | $n=6$ (1-step / BT$\le 4$ / BT$\le 5$) | $n=7$ | $n=8$ | $n=9$ | $n=10$ | $n=11$ | $n=12$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **$\Delta^+ \le 2$ OriSC** | 45.4% / 37.2% / 45.4% | 43.6% / 32.4% / 34.5% | 37.5% / 27.6% / 28.9% | 30.2% / 20.8% / 23.3% | 25.4% / 14.3% / 16.1% | 22.9% / 11.6% / 12.9% | 20.7% / 9.8% / 11.7% |
| **$\Delta^+ \le 2$ GenSC** | 50.0% / 47.6% / 50.0% | 50.0% / 46.8% / 47.5% | 42.8% / 39.4% / 40.2% | 35.2% / 29.1% / 31.6% | 30.8% / 23.5% / 25.2% | 28.9% / 20.6% / 22.1% | 25.4% / 14.9% / 16.6% |
| **$\Delta^- \le 2$ OriSC** | 74.3% / 60.5% / 74.3% | 78.3% / 52.0% / 63.9% | 79.4% / 46.6% / 52.7% | 80.0% / 37.5% / 42.5% | 79.5% / 30.1% / 33.0% | 77.0% / 21.6% / 23.8% | 76.9% / 18.4% / 20.1% |
| **$\Delta^- \le 2$ GenSC** | 91.4% / 88.4% / 91.4% | 90.3% / 78.3% / 82.5% | 88.3% / 69.6% / 72.0% | 87.2% / 58.5% / 61.2% | 86.2% / 50.5% / 52.5% | 85.9% / 40.8% / 42.9% | 85.5% / 34.4% / 36.4% |

**Escaper Anatomy ($n = 6, 7$):**
- On $\Delta^+ \le 2$, genuine 1-step escapers at $n = 6$ (e.g., OriSC `0->1 0->2 1->2 1->3 2->4 2->5 3->0 3->5 4->3 4->5 5->0 5->1` and GenSC `0->3 0->4 1->2 1->4 2->0 2->3 3->1 3->4 4->0 4->5 5->2 5->3`) are **strictly 2-out-regular** ($d^+(v) = 2$ for every $v$), so no $d^+ = 1$ bridge/subdivision rule applies and every $|B_k| = 2$ lacks a common half-blocker $c$.
- On $\Delta^- \le 2$, 1-step reduction already reaches 74.3%–80.0% (OriSC) and 85.5%–91.4% (GenSC); escapers have girth-$\ge 4$ bypasses where $B_k \not\subseteq N^-_H[A_k]$ or non-half-blocked $|B_k| \ge 2$.
- **Key Takeaway:** The single highest-leverage missing deterministic Strong-$P$ reduction is a **2-out-regular / non-half-blocked $|B_k| = 2$** reduction (plus relaxed-2-reach single-vertex deletion when $B_k \not\subseteq N^-_H[A_k]$).

---

## Verification Summary

`python3 scratch/sqk-lane-audit-l219-and-deterministic-strongp-lifting/verify_all.py` exits `0` with 100% exact integer/`Fraction` arithmetic:
- **Suite 1 (Theorem B+ unified $B_1/B_0$ audit):** 64 exact `Fraction` lifts ($L = 3, 4, 5, 6$, $\beta = 0$, adversarial $w \not\to p$ with $b_1 = c_2 = 1/2$).
- **Suite 2 (New JSS Reductions C+, A++, D+, E):** 120 strict exact `Fraction` lifts (30 each) + sharp C+ witness.
- **Suite 3 (Deterministic Strong-$P$ Lifting Audit):** 150 constructive lifts (Sink: 20, A/A+/A++: 30, B/B+: 30, C/C+: 25, D/D+: 25, E: 20).
- **Suite 4 (Target 2 Expanded Strong-$P$ Toolkit):** Modular Substitution (7v $\to$ 9v refutation + 20 kernel lifts), SCC (10v & 12v refutations + 16/16 Sink-$C_2$ + 64/64 Sink-$C_3$), Single-Vertex Deletion `SVD_HB+` (30 lifts + 5v $\to$ 6v sharpness), Digon Deletion (25 lifts + 6v $\Delta^- \le 2$ sharpness).
- **Suite 5 (Base-Case Certification):** All 2,429 source-free digraphs on $n \le 4$ satisfy Strong-$P$ (0 failures).
