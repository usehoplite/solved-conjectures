# SQK Lane 213: Independent Audit of Lane 209, Grand Unification (`Thm 2.D+`), and $\Delta^+ \le 2$ / $\Delta^{\pm} \le 3$ JSS Frontier

**Scope & Workspace:** All work is strictly confined to `scratch/sqk-lane-audit-l209-unified-hb-and-kbranch-hb-d3/`. No tracked repository or Lean files were modified. All finite theorem certifications, refutations, and LP checks in `verify_all.py` use exact integer / `fractions.Fraction` arithmetic. The C++17 screens (`screen_d3_unified.cpp`, `screen_d2_exh.cpp`) use floating-point simplex for fast exploratory screening and are explicitly labeled as exploratory.

---

## Executive Summary

1. **Target 1 — Independent Audit of Lane 209 (`sc_2fdb7b6062019f1618b01dc6de282013bea893baa4127ef9277a1ac1b5d165d4`): ALL THREE RESULTS AIRTIGHT (with one sharp hypothesis clarification on Sub-Residual `Thm 2.1''`).**
   - **Lane 209 Theorem 2.1 (Unified `HB+` / `Any-v` / `Pair-v` Lift):** **AIRTIGHT.** Independently proved from first principles across all four components (`3.1++`, `Any-v`, `Pair-v`, `HB+`), checking digons, sinks in $H$, $|K| \ge 2$, non-SC $H$, adjacent/in-$B_k$ witnesses $(v_1, v_2)$, and universal QK-incompatibility over all $Q \in \mathcal{QK}(H)$. Verified constructively in exact `Fraction` arithmetic on **150/150** strict non-L206 lifts (`3.1++=39`, `Any-v=12`, `Pair-v=4`, `HB+=16`, `digons=143`, `H-sinks=78`, `non-SC=80`, `|K|>=2=35`, `pairv_adj=2`, `exhaust_HB_checks=36`).
   - **Lane 209 Theorem 2.2 (`HB+` Generalized Partial-Drop $(A_1, A_2)$ Lift):** **AIRTIGHT.** Independently proved for arbitrary $\Delta^-$ and $|M_i(a)| \ge 2$, checking multiple $a \in A_i$, shared half-blockers, digons, sinks, and empty $D_i$. Verified constructively in exact `Fraction` arithmetic on **60/60** strict $|M_i(a)| \ge 2$ lifts (`|A_i|>=2=6`, `digons=60`, `sinks=32`, `empty_Di=2`).
   - **Refutation of Universal Upgraded Theorem 2.1' & Sub-Residual Theorem 2.1'':** **AIRTIGHT**, with the explicit requirement that each leaf base $B_j$ must (i) 1-cover the root $k_0$ and (ii) 2-reach all of $V(D)$ (so that vertices in $F_j \setminus S_j$ remain 2-reached by $B_j \cup I_{S_j}$ without relying on $I_{S_j}$). Verified on an explicit purely oriented SC $n=64$ witness `D64_Escape_All` ($K_4 + C_3 + P_{19} + P'_{19} + B_{19}$): Upgraded `Thm 2.1'` has $0$ residual half-blockers in $F_1, F_2$ (forcing $c(p) \le 3/8 < 1/2$ on $C_3$), whereas Sub-Residual `Thm 2.1''` with $S_j = P_{19} \subsetneq F_j$ seals `D64_Escape_All` at exact `max_inc = 1/2, min_cov = 1/2`. Also verified on **40/40** adversarial non-tournament-adjacent $|K|=4$ lifts.

2. **Target 2 — Grand Unification: NEW Theorem 2.D+ (`Iterative-Peeling k-Branch HB+ Partial-Drop JSS Lift`) & Combined $\Delta^{\pm} \le 3$ Screen.**
   - Proved **Theorem 2.D+** cleanly, unifying Lane 209's `HB+` half-blockers (arbitrary $|M_i(a)| \ge 2$) with Lane 210's iterative source-peeling $k$-branch weighted partial-drop. Caught and resolved a sharp edge case in the `(P3)` peeling check: `L206 3.1+` implicitly assumes $N^-_H(a) \subseteq M_k$ and is **invalid** when $M_k = \emptyset$ (as in `(P3)`); restricting `(P3)` to `Any-v` / `Pair-v` (or guarding `L206 3.1+` by $N^-_H(a) \subseteq A_k \cup M_k$) makes the proof and implementation 100% airtight.
   - Verified constructively in exact `Fraction` arithmetic on **70/70** strict $(|M_i(a)| \ge 2, k \ge 3, \text{no } k \le 2)$ lifts (`S_i!=empty=69`, `non_unif_lam=66`, `digons=27`, `sinks=66`, `non_SC_Di=66`, `empty_Di=64`).
   - **Exploratory C++17 Combined Screen (`Unified HB+ + Thm 2.D+ + HB Serial-Star + Modular`):**
     - Random oriented SC $\Delta^+ \le 3$ ($N=2000$): **99.0%** ($n=8$), **98.9%** ($n=10$), **98.9%** ($n=11$), **98.2%** ($n=12$).
     - Random oriented SC $\Delta^- \le 3$ ($N=2000$): **99.2%** ($n=8$), **99.0%** ($n=10$), **98.3%** ($n=11$), **97.2%** ($n=12$).
     - 3-regular oriented SC ($N=500$): **100.0%** at $n = 8, 9, 10, 11, 12$ ($0$ escapers); at $n=7$, $C_7(1,2,3)$ is sealed by `Thm 2.D+ (k=2)` while Paley $P_7 = C_7(1,2,4)$ escapes all 4 reducers (trivially sealed by uniform JSS $1/7$).
     - **Escaper anatomy:** 100% of surviving $\Delta^{\pm} \le 3$ escapers still admit a source-free vertex deletion $D - k$ and satisfy $\min d^+ = \min d^- = 1$ (sparse long-cycle oriented digraphs with few 3-cycles).

3. **Target 3 — $\Delta^+ \le 2$ Exhaustive Screen & Unconditional Infinite Class Theorem 3.1.**
   - **Exhaustive $\Delta^+ \le 2$ Screen (`screen_d2_exh.cpp`):**
     - General SC $\Delta^+ \le 2$ (arbitrary digons): **0 escapers** across all $n \le 5$ ($1 + 18 + 651 + 39{,}780 = 40{,}450$ labeled SC digraphs).
     - Oriented SC $\Delta^+ \le 2$: **0 escapers** for $n = 3, 4, 5$ ($2 + 66 + 4{,}398 = 4{,}466$ digraphs); at $n = 6$, out of $432{,}000$ labeled oriented SC $\Delta^+ \le 2$ digraphs, exactly **360** escape `Unified HB+ + Thm 2.D+ (size <= 2) + HB Serial-Star + Modular`. All 360 are isomorphic to a single bipartite 6-vertex digraph $E_6$ ($0 \to 1 \to 2 \to 3 \to 0,\; 3 \to 4 \to 5 \to 2$, $|\mathrm{Aut}(E_6)| = 2$, $6!/2 = 360$), which is sealed by `Thm 2.D+` with $|A_i|=3$ ($A_1 = \{0,2,4\}, A_2 = \{1,3,5\}$, exact JSS `max_inc = 1/2, min_cov = 1`).
     - On larger $n = 7 \dots 12$, exploratory sampling shows `size <= 2` reducers drop from 96.9% ($n=7$) to 81.0% ($n=12$) on sparse/long-cycle $\Delta^+ \le 2$ digraphs, so `Unified HB+ + Thm 2.D+ (size <= 2)` alone does **not** yet close $\mathrm{JSS}$ for all $\Delta^+ \le 2$.
   - **Unconditional Infinite Class Theorem 3.1 (Common-Blocker 3-Cycle Elimination):** Proved as an immediate corollary of `Unified HB+` that any source-free digraph reducible to a JSS base by iteratively deleting a vertex $k$ with $H = D - k$ source-free, $B_k \subseteq N^-_H(A_k)$, and a common blocker $c_k \in V(H) \setminus B_k$ with $N^-_H(c_k) \subseteq A_k$ and $B_k \subseteq N_H(c_k)$ unconditionally satisfies $\mathrm{JointStrongSim}(D)$. Verified constructively via a 5-step purely oriented SC non-modular chain ($n = 5 \dots 10$, $|B_k| = 2$) in exact `Fraction` arithmetic.

---

## Preliminaries & Exact Definitions

For a finite loopless digraph $D = (V, E)$:
- $N^+(v) = \{u : v \to u\}$, $N^-(v) = \{u : u \to v\}$, $N^+[v] = N^+(v) \cup \{v\}$, $N^-[v] = N^-(v) \cup \{v\}$, $N(v) = N^+(v) \cup N^-(v)$ (undirected open neighborhood, allowing digons).
- $R_D(v) = \{v\} \cup N^-_D(v) \cup N^{--}_D(v)$ is the set of vertices that 2-reach $v$ in $D$.
- An **independent quasi-kernel (QK)** $Q \subseteq V$ is an independent set ($u, v \in Q \implies u \notin N(v)$) such that $Q \cap R_D(v) \ne \emptyset$ for every $v \in V$.
- $D$ satisfies **Joint Strong Simulation ($\mathrm{JSS}(D)$)** if there exists a probability distribution $\mu$ on $\mathcal{QK}(D)$ such that for every $v \in V$:
  1. **Inclusion bound:** $\Pr_{Q \sim \mu}[v \in Q] \le \frac{1}{2}$;
  2. **1-Coverage bound:** $\Pr_{Q \sim \mu}[v \in N^+_D[Q]] = \Pr_{Q \sim \mu}[Q \cap N^-_D[v] \ne \emptyset] \ge \frac{1}{2}$.

For a source-free subdigraph $H$ and a forbidden set $F \subseteq V(H)$:
- A vertex $u \in V(H) \setminus F$ is **QK-dead avoiding $F$** if there exists $w \in V(H)$ such that $R_H(w) \subseteq F \cup N_H(u)$. (Then no $Q \in \mathcal{QK}(H)$ with $Q \cap F = \emptyset$ can contain $u$, because $u \in Q$ forbids $N_H(u)$, leaving $Q \cap R_H(w) = \emptyset$.)
- Two vertices $u, v \in V(H) \setminus F$ are **QK-incompatible avoiding $F$** if either (i) $u = v$ is QK-dead avoiding $F$, (ii) $u$ and $v$ are adjacent in $H$ ($u \to v$ or $v \to u$), or (iii) there exists $w \in V(H)$ such that $R_H(w) \subseteq F \cup N_H(u) \cup N_H(v)$. (Then no $Q \in \mathcal{QK}(H)$ with $Q \cap F = \emptyset$ can contain both $u$ and $v$.)

---

## Target 1: Independent Audit of Lane 209 (`sc_2fdb7b6062019f1618b01dc6de282013bea893baa4127ef9277a1ac1b5d165d4`)

### 1.1 Audit of Lane 209 Theorem 2.1 (Unified `HB+` & `Any-v` / `Pair-v` Lift)

**Theorem (Lane 209 Thm 2.1).** Let $D$ be a finite loopless source-free digraph and $K \subseteq V(D)$ a nonempty independent set such that $H = D - K$ is source-free and satisfies $\mathrm{JSS}(H)$. For each $k \in K$, set $A_k = N^-_D(k) \cap V(H)$, $B_k = (N^+_D(k) \cap V(H)) \setminus A_k$ (digon neighbors $a \in N^-_D(k) \cap N^+_D(k)$ stay in $A_k$), and $M_k = N^-_H(A_k) = \bigcup_{a \in A_k} N^-_H(a)$. Suppose for every $k \in K$:
1. $A_k \ne \emptyset$.
2. **(`HB+` Half-Blocker):** Let $B_k^{\mathrm{live}} = \{b \in B_k : b \text{ is not QK-dead avoiding } A_k\}$. Either $|B_k^{\mathrm{live}}| \le 1$, or there exists $c_k \in V(H)$ such that, letting $U_k = (N^-_H[c_k] \setminus A_k) \setminus \{u : u \text{ is QK-dead avoiding } A_k\}$, we have $U_k \cap B_k^{\mathrm{live}} = \emptyset$ and every pair $(b, u) \in B_k^{\mathrm{live}} \times U_k$ is QK-incompatible avoiding $A_k$.
3. **(Universal 2-Reach Obstruction):** For every $b \in B_k \setminus M_k$, either $b$ is QK-dead avoiding $A_k$, or letting $F = A_k \cup M_k \cup N_H(b)$, one of the following holds:
   - **(`3.1++`):** $\exists a \in A_k$ with $R_H(a) \subseteq F$;
   - **(`Any-v`):** $\exists v \in V(H)$ with $R_H(v) \subseteq F$;
   - **(`Pair-v`):** $\exists v_1, v_2 \in V(H)$ with $b \notin R_H(v_1) \cup R_H(v_2)$ such that $X_1 = R_H(v_1) \setminus F$ and $X_2 = R_H(v_2) \setminus F$ are disjoint and every pair $(x_1, x_2) \in X_1 \times X_2$ is QK-incompatible avoiding $F$.

Then $D$ satisfies $\mathrm{JSS}(D)$.

**Proof & Edge-Case Audit.**
Let $\nu$ be a $\mathrm{JSS}(H)$ distribution. For each $Q \in \mathcal{QK}(H)$ and $k \in K$, partition $\mathcal{QK}(H)$ into:
- $E_{\mathrm{in}}(k) = \{Q : Q \cap A_k \ne \emptyset\}$ (here $k$ is 1-covered by $Q$);
- $E_{\mathrm{out}}(k) = \{Q : Q \cap A_k = \emptyset \text{ and } Q \cap B_k \ne \emptyset\}$ (here $k$ cannot be added because of $b \in Q \cap B_k$);
- $E_{\mathrm{free}}^{(2)}(k) = \{Q : Q \cap (A_k \cup B_k) = \emptyset \text{ and } Q \cap M_k \ne \emptyset\}$ (here $k$ is already 2-reached by $Q$ via $M_k \to A_k \to k$, and can be added or omitted);
- $E_{\mathrm{free}}^{(3)}(k) = \{Q : Q \cap (A_k \cup B_k \cup M_k) = \emptyset\}$ (here $k$ must be added).

*Claim 1 (2-reachability on $E_{\mathrm{out}}(k)$):* For every $Q \in E_{\mathrm{out}}(k)$, $Q \cap M_k \ne \emptyset$, so $Q$ 2-reaches $k$.
*Proof:* Pick $b \in Q \cap B_k$. Since $Q \cap A_k = \emptyset$, $b$ cannot be QK-dead avoiding $A_k$. If $b \in M_k$, we are done. Otherwise assume for contradiction $Q \cap M_k = \emptyset$. Since $b \in Q$ and $Q$ is independent, $Q \cap F = \emptyset$ where $F = A_k \cup M_k \cup N_H(b)$ (note $b \notin F$ because $b \notin A_k \cup M_k$ and $H$ is loopless).
- Under `3.1++` or `Any-v`: $R_H(v) \subseteq F$ implies $Q \cap R_H(v) \subseteq Q \cap F = \emptyset$, contradicting $Q \in \mathcal{QK}(H)$.
- Under `Pair-v`: Since $b \notin R_H(v_i)$ and $Q \cap F = \emptyset$, $Q$ must contain some $x_1 \in X_1 = R_H(v_1) \setminus F$ and some $x_2 \in X_2 = R_H(v_2) \setminus F$. Since $X_1 \cap X_2 = \emptyset$, $x_1 \ne x_2$. Since $(x_1, x_2)$ is QK-incompatible avoiding $F$, no $Q \in \mathcal{QK}(H)$ disjoint from $F$ can contain both $x_1$ and $x_2$, contradiction!
*Edge-case check for `Pair-v`:* $v_1, v_2$ may be adjacent to each other, or even in $B_k$ (if $v_i \in B_k \setminus \{b\}$ and $b \notin R_H(v_i)$), because the argument uses ONLY that $v_1, v_2 \in V(H)$ must each be 2-reached by $Q$ and $b \notin R_H(v_i)$!

*Claim 2 (`HB+` forces $\Pr_\nu[E_{\mathrm{out}}(k)] \le 1/2$ and $\Pr_\nu[E_{\mathrm{free}}^{(3)}(k)] \le 1/2$):*
- First, $\Pr_\nu[E_{\mathrm{out}}(k)] \le 1/2$: If $|B_k^{\mathrm{live}}| = 0$, $E_{\mathrm{out}}(k) = \emptyset$. If $B_k^{\mathrm{live}} = \{b\}$, then $E_{\mathrm{out}}(k) \subseteq \{b \in Q\}$, which has probability $\le 1/2$ by $\mathrm{JSS}(H)$ inclusion. Otherwise, let $c_k \in V(H)$ be the `HB+` witness. For any $Q \in E_{\mathrm{out}}(k)$, $Q \cap A_k = \emptyset$ and there is $b \in Q \cap B_k^{\mathrm{live}}$. Could $Q \cap N^-_H[c_k] \ne \emptyset$? Any $u \in Q \cap N^-_H[c_k]$ cannot lie in $A_k$ and cannot be QK-dead avoiding $A_k$, so $u \in U_k$. Since $U_k \cap B_k^{\mathrm{live}} = \emptyset$, $u \ne b$; and since $(b, u)$ is QK-incompatible avoiding $A_k$, no $Q \in \mathcal{QK}(H)$ disjoint from $A_k$ can contain both $b$ and $u$. Thus $E_{\mathrm{out}}(k) \cap \{c_k \in N^+_H[Q]\} = \emptyset$ for EVERY $Q \in \mathcal{QK}(H)$! Since $\Pr_\nu[c_k \in N^+_H[Q]] \ge 1/2$ by $\mathrm{JSS}(H)$ 1-coverage, $\Pr_\nu[E_{\mathrm{out}}(k)] \le 1 - 1/2 = 1/2$.
- Second, $\Pr_\nu[E_{\mathrm{free}}^{(3)}(k)] \le 1/2$: Pick any $a \in A_k$ (exists since $A_k \ne \emptyset$). By definition $N^-_H[a] \subseteq A_k \cup M_k$. On $E_{\mathrm{free}}^{(3)}(k)$, $Q \cap (A_k \cup M_k) = \emptyset$, so $Q \cap N^-_H[a] = \emptyset$. By $\mathrm{JSS}(H)$ 1-coverage at $a$, $\Pr_\nu[E_{\mathrm{free}}^{(3)}(k)] \le 1 - \Pr_\nu[a \in N^+_H[Q]] \le 1/2$.

*Claim 3 (Lift construction & JSS verification):*
For each $k \in K$, let $r_k^{(3)} = \Pr_\nu[E_{\mathrm{free}}^{(3)}(k)] \le 1/2$ and $r_k^{(2)} = \Pr_\nu[E_{\mathrm{free}}^{(2)}(k)]$. Set $\theta_k = 0$ if $r_k^{(2)} = 0$, else $\theta_k = \min\big(1, \frac{1/2 - r_k^{(3)}}{r_k^{(2)}}\big) \in [0, 1]$. Given $Q \sim \nu$, independently for each $k \in K$: add $k$ with probability $1$ on $E_{\mathrm{free}}^{(3)}(k)$, with probability $\theta_k$ on $E_{\mathrm{free}}^{(2)}(k)$, and $0$ otherwise.
- **Valid QK of $D$:** Since $K$ is independent and $k$ is added only when $Q \cap (A_k \cup B_k) = \emptyset$, $Q'$ is independent. Every $v \in V(H)$ is 2-reached by $Q \subseteq Q'$. Every $k \in K$ is 1-covered on $E_{\mathrm{in}}(k)$, 2-reached on $E_{\mathrm{out}}(k)$ (Claim 1) and $E_{\mathrm{free}}^{(2)}(k)$, and in $Q'$ on $E_{\mathrm{free}}^{(3)}(k)$.
- **Digons, sinks, non-SC, $|K| \ge 2$:** Digon neighbors of $k$ sit in $A_k$ (so $Q \cap A_k \ne \emptyset$ 1-covers $k$ and forbids adding $k$). Sinks in $H$ and non-SC $H$ are handled transparently because $\mathrm{JSS}(H)$ and $R_H(v)$ require only that $H$ is source-free. Adding $k \in K$ does not alter inclusion of $v \in V(H)$ and can only increase 1-coverage of $v \in V(H)$. For $k \in K$: $\Pr[k \in Q'] = r_k^{(3)} + \theta_k r_k^{(2)} \le 1/2$. For 1-coverage of $k$: if $\theta_k < 1$, then $r_k^{(3)} + \theta_k r_k^{(2)} = 1/2$ so $\Pr[k \in N^+_D[Q']] \ge \Pr[k \in Q'] = 1/2$; if $\theta_k = 1$, then $k$ is 1-covered on $E_{\mathrm{in}}(k) \cup E_{\mathrm{free}}^{(2)}(k) \cup E_{\mathrm{free}}^{(3)}(k) = \mathcal{QK}(H) \setminus E_{\mathrm{out}}(k)$, which has probability $1 - \Pr_\nu[E_{\mathrm{out}}(k)] \ge 1/2$. $\square$

**Audit Verdict:** **100% AIRTIGHT.** Exact verification in `verify_all.py` (`audit_1_1_thm21`): **150/150** strict non-L206 exact `Fraction` lifts pass (`3.1++=39`, `Any-v=12`, `Pair-v=4`, `HB+=16`, `digons=143`, `H-sinks=78`, `non-SC=80`, `|K|>=2=35`, `pairv_adj=2`, `exhaust_HB_checks=36`).

---

### 1.2 Audit of Lane 209 Theorem 2.2 (`HB+` Generalized Partial-Drop $(A_1, A_2)$ Lift)

**Theorem (Lane 209 Thm 2.2).** Let $D$ be a finite loopless source-free digraph and $A_1, A_2 \subseteq V(D)$ disjoint nonempty independent sets with $A_2 \subseteq N^+_D(A_1)$ and $A_1 \subseteq N^+_D(A_2)$. For $i \in \{1, 2\}$, let $D_i = D - (A_i \cup N^+_D(A_i))$ be source-free (possibly empty) and satisfy $\mathrm{JSS}(D_i)$. For each $a \in A_i$, let $M_i(a) = N^-_D(a) \cap V(D_i)$. Suppose that for every $i \in \{1, 2\}$ and every $x \in N^+_D(A_i) \setminus A_{3-i}$, letting $N_i(x) = N^-_D(x) \cap V(D_i)$, there exists $a \in A_i \cap N^-_D(x)$ such that either:
- $|M_i(a) \setminus N_i(x)| \le 1$, or
- $M_i(a) \setminus N_i(x)$ admits a `HB+` half-blocker $c \in V(D_i)$ avoiding $N_i(x)$ (as defined in Thm 2.1).

Then $D$ satisfies $\mathrm{JSS}(D)$ via the 50/50 mixture $\mu = \frac{1}{2}\mu_1 + \frac{1}{2}\mu_2$, where $\mu_i$ pushes $\nu_i \in \mathrm{JSS}(D_i)$ forward via $Q \mapsto Q'_i = Q \cup \{a \in A_i : M_i(a) \cap Q = \emptyset\}$.

**Proof & Edge-Case Audit.**
1. **Valid QK:** Since $N^+_D(A_i) \cap V(D_i) = \emptyset$, there are no arcs from $A_i$ to $V(D_i)$, and $a \in A_i$ is added only when $M_i(a) \cap Q = \emptyset$ (no arcs from $Q$ to $a$). Since $A_i$ and $Q$ are independent, $Q'_i$ is independent. Every $v \in V(D_i)$ is 2-reached by $Q$. Every $a \in A_i$ is either in $Q'_i$ or 1-covered by $Q \cap M_i(a)$. Every $x \in N^+_D(A_i)$ has $a \in A_i \cap N^-_D(x)$, so $x$ is 1-covered if $a \in Q'_i$, and 2-reached via $u \to a \to x$ if $u \in M_i(a) \cap Q \ne \emptyset$. (Empty $D_i$ simply yields $Q'_i = A_i$, which 1-covers $A_i \cup N^+_D(A_i) = V(D)$.)
2. **Inclusion $\le 1/2$:** Each $v \in V(D)$ lies in $V(D_i)$ (branch inclusion $\le 1/2$), in $A_i$ (branch inclusion $\le 1$, and $v \in A_i \subseteq N^+_D(A_{3-i})$ so branch $3-i$ inclusion is $0$), or in $N^+_D(A_i) \setminus A_{3-i}$ (branch inclusion $0$). Averaging $\frac{1}{2}p_1 + \frac{1}{2}p_2 \le \frac{1}{2}$ holds for every $v \in V(D)$.
3. **1-Coverage $\ge 1/2$:**
   - $v \in A_i$: 1-covered with probability $1$ in branch $i$ (either $v \in Q'_i$ or $M_i(v) \cap Q \ne \emptyset$), so $\frac{1}{2} c_1(v) + \frac{1}{2} c_2(v) \ge \frac{1}{2}$.
   - $v \in V(D_i) \cap V(D_{3-i})$: both branches give $\ge 1/2$.
   - $x \in N^+_D(A_i) \setminus A_{3-i}$: in branch $i$, $x$ fails to be 1-covered only if $Q \cap N_i(x) = \emptyset$ and $Q \cap M_i(a) \ne \emptyset$ (for the chosen $a \in A_i \cap N^-_D(x)$), i.e. $Q \cap (M_i(a) \setminus N_i(x)) \ne \emptyset$ while $Q \cap N_i(x) = \emptyset$. By the exact same `HB+` argument as Thm 2.1 Claim 2, this failure event has probability $\le 1/2$ under $\nu_i$. Thus $c_i(x) \ge 1/2$! Since $x$ is also in $V(D_{3-i})$ or $N^+_D(A_{3-i}) \setminus A_i$, $c_{3-i}(x) \ge 1/2$ as well, so $\frac{1}{2}(c_1(x) + c_2(x)) \ge \frac{1}{2}$.
   - **Shared half-blockers, multiple $a \in A_i$, digons, sinks:** Each vertex $x$ is checked marginally via linearity of expectation, so multiple $x$ may freely share the same `HB+` vertex $c \in V(D_i)$. Digons inside $D_i$ or between $A_i$ and $N^+_D(A_i)$ do not affect independence of $Q'_i$ (since $N^+_D(A_i)$ is excluded from $Q'_i$). $\square$

**Audit Verdict:** **100% AIRTIGHT.** Exact verification in `verify_all.py` (`audit_1_2_thm22`): **60/60** strict $|M_i(a)| \ge 2$ exact `Fraction` lifts pass (`|A_i|>=2=6`, `digons=60`, `sinks=32`, `empty_Di=2`).

---

### 1.3 Audit of Universal Upgraded `Thm 2.1'` Refutation & Sub-Residual `Thm 2.1''`

**Sub-Residual Theorem 2.1'' (Distributional Quarter-Kernel + 3-Leaf Closure on $S_j \subseteq F_j$).**
Let $D$ be a finite loopless source-free digraph with an independent out-kernel $K = \{k_0, k_1, k_2, k_3\}$ ($V(D) = N^+_D[K]$). Suppose for each $j \in \{1, 2, 3\}$ there is an independent leaf base $B_j \subseteq V(D)$ containing $k_j$ and a source-free subdigraph $S_j \subseteq F_j = D - N_D[B_j]$ satisfying $\mathrm{JSS}(S_j)$ such that:
1. **(Root 1-coverage):** $k_0 \in N^+_D(B_j)$ for at least 2 of the 3 branches (or $B_j$ 1-covers $k_0$ for all $j=1,2,3$ so $c(k_0) \ge 1/2$);
2. **(Full 2-reachability of $V(D)$ — critical for $F_j \setminus S_j$!):** For every $j \in \{1, 2, 3\}$ and every $I \in \mathcal{QK}(S_j)$, every vertex in $F_j \setminus S_j$ (and in $V(D) \setminus V(S_j)$) is 2-reached by $B_j \cup I$ (in particular, if $B_j$ itself 2-reaches all of $V(D)$, this holds automatically for every $S_j \subseteq F_j$!);
3. **(Marginal JSS balance):** Under the uniform 4-branch mixture $\mu = \frac{1}{4}\delta_K + \frac{1}{4}\sum_{j=1}^3 (B_j \cup \nu_{S_j})$, every $v \in V(D)$ satisfies $p_\mu(v) \le 1/2$ and $c_\mu(v) \ge 1/2$ (note that since $K$ 1-covers all of $V(D)$, each $v$ needs only $\sum_{j=1}^3 c_j(v) \ge 1$).

**Why $F_j \setminus S_j$ remains 2-reached:** When $S_j \subsetneq F_j$, a QK $I \in \mathcal{QK}(S_j)$ is only guaranteed to 2-reach $S_j$, NOT $F_j \setminus S_j$. Therefore, $B_j \cup I$ is a valid QK of $D$ if and only if every vertex in $F_j \setminus S_j$ (and in $N_D[B_j]$) is 2-reached by $B_j$ (or by $I$); having $B_j$ 2-reach all of $V(D)$ is the clean sufficient condition verified in `D64_Escape_All` and all 40 adversarial lifts.

**Explicit Purely Oriented SC $n=64$ Witness (`D64_Escape_All`):**
- Vertices: $K = \{0,1,2,3\}$, $C_3 = \{4,5,6\}$, $P_{19} = \{7..25\}$, $P'_{19} = \{26..44\}$, $B_{19} = \{45..63\}$ (each 19-block is a Paley tournament $P_{19}$).
- Arcs: $0 \to C_3 \cup P_{19} \cup B_{19}$; partition $P'_{19}$ into 3 parts $P'_{19,1}, P'_{19,2}, P'_{19,3}$ with $j \to P'_{19,j} \to 0$; designate $u_j \in P'_{19,(j \bmod 3)+1}$ (non-adjacent to $j, P_{19}, B_{19}$) so leaf base $B_j = \{j, u_j\}$ is independent and 1-covers $0$; all other $u \in P'_{19,j}$ send arcs to $K \setminus \{j\}$, $P_{19}$, $B_{19}$, $C_3$ (so $B_j$ 2-reaches all 64 vertices); $C_3 \to \{1,2,3\}$ ($C_3$ is 3-blocked); $P_{19} \to C_3$; $B_{19} \to P_{19}$ (destroying every residual half-blocker in $F_1, F_2$ for $C_3$); and $3 \to B_{19}$ (so Branch 3 covers $B_{19}$ directly).
- **Refutation of Upgraded `Thm 2.1'`:** In Branches $j \in \{1, 2\}$, $P_{19} \cup B_{19} \subseteq F_j^{\mathrm{core}}$, and because $B_{19} \to P_{19}$ while $B_{19} \cap N^-(C_3) = \emptyset$, no vertex $x \in F_j^{\mathrm{core}}$ has $N^-_{F_j^{\mathrm{core}}}[x] \subseteq N^-_D(p)$ for any $p \in C_3$. Thus Upgraded `Thm 2.1'` gives $c_1(p) = c_2(p) = 0$ and at most $c(p) = (1 + 0 + 0 + 1/2)/4 = 3/8 < 1/2$.
- **Exact Sealing via Sub-Residual `Thm 2.1''`:** Choosing $S_j = P_{19} \subsetneq F_j$ with uniform JSS $\frac{1}{19}$ on singletons $\{u\}$ ($u \in P_{19}$) gives a valid exact `Fraction` JSS distribution on `D64_Escape_All` with `max_inc = 1/2`, `min_cov = 1/2` (verified in `verify_all.py` `audit_1_3_subresidual_thm21pp`, along with **40/40** adversarial non-tournament-adjacent $|K|=4$ lifts).

**Audit Verdict:** **AIRTIGHT** (with the explicit leaf-base 1-coverage of $k_0$ and 2-reachability of $V(D)$ conditions).

---

## Target 2: Grand Unification — NEW Theorem 2.D+ & Combined $\Delta^{\pm} \le 3$ Screen

### 2.1 Statement and Proof of Theorem 2.D+ (Iterative-Peeling $k$-Branch `HB+` Partial-Drop JSS Lift)

**Theorem 2.D+.** Let $D = (V, E)$ be a finite loopless source-free digraph. For any nonempty independent set $A \subseteq V(D)$, define the **iterative-peeling branch** $\mathcal{B}(A)$ as follows:
1. Let $R_0 = V(D) \setminus (A \cup N^+_D(A))$, and iteratively peel all sources of $R_0$ until reaching the unique maximal source-free induced subdigraph $D_A \subseteq R_0$ (possibly empty); let $S_A = R_0 \setminus V(D_A)$ be the set of peeled vertices, and for each $a \in A$ let $M_A(a) = N^-_D(a) \cap V(D_A)$.
2. **(Peeled-Source 2-Reachability):** Call $\mathcal{B}(A)$ **valid** if $D_A$ satisfies $\mathrm{JSS}(D_A)$ and for every $s \in S_A$, letting $R_A(s) = (N^-_D(s) \cup N^{--}_D(s)) \cap V(D_A)$ and $A_2(s) = N^{--}_D(s) \cap A$, at least one of the following holds:
   - **(P1):** $\exists a \in A_2(s)$ with $M_A(a) = \emptyset$;
   - **(P2):** $V(D_A) \ne \emptyset$ and $\exists w \in V(D_A)$ with $R_{D_A}(w) \subseteq R_A(s)$;
   - **(P3):** $V(D_A) \ne \emptyset$ and $\exists a \in A_2(s)$ such that every $b \in M_A(a) \setminus R_A(s)$ is obstructed from appearing in any $Q \in \mathcal{QK}(D_A)$ disjoint from $R_A(s)$ via `is_qk_dead`, `Any-v`, or `Pair-v` with forbidden set $F = R_A(s) \cup N_{D_A}(b)$ (i.e., with $M_k = \emptyset$).
3. **(Exact Per-Branch JSS Credits):** For a valid branch $\mathcal{B}(A)$, define $p_A^{\mathrm{ub}}(v), c_A^{\mathrm{lb}}(v) \in \{0, 1/2, 1\}$ for every $v \in V(D)$:
   - If $v \in V(D_A)$: $p_A^{\mathrm{ub}}(v) = 1/2$, $c_A^{\mathrm{lb}}(v) = 1/2$.
   - If $v \in A$: $c_A^{\mathrm{lb}}(v) = 1$; and $p_A^{\mathrm{ub}}(v) = 1/2$ if $V(D_A) \ne \emptyset$ and $\exists w \in V(D_A)$ with $N^-_{D_A}[w] \subseteq M_A(v)$, else $p_A^{\mathrm{ub}}(v) = 1$.
   - If $v \in N^+_D(A)$: $p_A^{\mathrm{ub}}(v) = 0$; letting $N_A(v) = N^-_D(v) \cap V(D_A)$ and $A_{\mathrm{in}}(v) = A \cap N^-_D(v)$:
     - $c_A^{\mathrm{lb}}(v) = 1$ if $\exists a \in A_{\mathrm{in}}(v)$ with $M_A(a) \subseteq N_A(v)$;
     - else $c_A^{\mathrm{lb}}(v) = 1/2$ if either (i) $\exists w \in V(D_A)$ with $N^-_{D_A}[w] \subseteq N_A(v)$, or (ii) $\exists a \in A_{\mathrm{in}}(v)$ such that $M_A(a) \setminus N_A(v)$ has size $\le 1$ or admits a `HB+` half-blocker $c \in V(D_A)$ avoiding $N_A(v)$;
     - else $c_A^{\mathrm{lb}}(v) = 0$.
   - If $v \in S_A$: $p_A^{\mathrm{ub}}(v) = 0$, $c_A^{\mathrm{lb}}(v) = 0$.

If there exist valid branches $\mathcal{B}(A_1), \dots, \mathcal{B}(A_k)$ ($k \ge 1$) and weights $\lambda_1, \dots, \lambda_k \ge 0$ with $\sum_{i=1}^k \lambda_i = 1$ such that for every $v \in V(D)$,
```math
\sum_{i=1}^k \lambda_i \, p_{A_i}^{\mathrm{ub}}(v) \le \frac{1}{2} \quad \text{and} \quad \sum_{i=1}^k \lambda_i \, c_{A_i}^{\mathrm{lb}}(v) \ge \frac{1}{2},
```
then $D$ satisfies $\mathrm{JSS}(D)$.

**Proof (All Edge Cases Checked).**
For each valid branch $i \in \{1, \dots, k\}$, let $\nu_i$ be a $\mathrm{JSS}(D_{A_i})$ distribution (for $V(D_{A_i}) = \emptyset$, $\nu_i = \delta_{\emptyset}$), and push $\nu_i$ forward to $\mu_i$ via $Q \mapsto Q'_i = Q \cup \{a \in A_i : M_{A_i}(a) \cap Q = \emptyset\}$.
1. **Valid QK of $D$:**
   - *Independence:* $A_i$ is independent, $Q \subseteq V(D_{A_i})$ is independent, no arcs go from $A_i$ to $V(D_{A_i})$ (since $N^+_D(A_i)$ was removed), and $a \in A_i$ is included only if $M_{A_i}(a) \cap Q = \emptyset$ (no arcs from $Q$ to $a$).
   - *2-reachability:* Every $v \in V(D_{A_i})$ is 2-reached by $Q$. Every $a \in A_i$ is either in $Q'_i$ or 1-covered by $Q \cap M_{A_i}(a)$. Every $x \in N^+_D(A_i)$ has $a \in A_i \cap N^-_D(x)$ and is either 1-covered by $a \in Q'_i$ or 2-reached via $u \to a \to x$ ($u \in Q \cap M_{A_i}(a)$). Every peeled vertex $s \in S_{A_i}$: if $Q \cap R_{A_i}(s) \ne \emptyset$, then $Q$ 2-reaches $s$; otherwise $Q \cap R_{A_i}(s) = \emptyset$:
     - Under `(P1)`, $M_{A_i}(a) = \emptyset \implies a \in Q'_i$, and $a \in A_2(s)$ 2-reaches $s$.
     - Under `(P2)`, $R_{D_{A_i}}(w) \subseteq R_{A_i}(s)$ contradicts $Q \cap R_{D_{A_i}}(w) \ne \emptyset$.
     - Under `(P3)`, no $b \in M_{A_i}(a) \setminus R_{A_i}(s)$ can lie in $Q$ (since $Q \cap R_{A_i}(s) = \emptyset$), hence $Q \cap M_{A_i}(a) = \emptyset \implies a \in Q'_i$, and $a \in A_2(s)$ 2-reaches $s$.
     *(Sharp implementation catch verified in `verify_all.py`: `L206 3.1+` cannot be applied inside `(P3)` because $M_k = \emptyset$ here and $N^-_{D_{A_i}}(a)$ need not lie in $R_{A_i}(s)$!)*
2. **Per-Branch Marginal Bounds:**
   - $v \in V(D_{A_i})$: $\Pr_{\mu_i}[v \in Q'_i] = \Pr_{\nu_i}[v \in Q] \le 1/2$, and $\Pr_{\mu_i}[v \in N^+_D[Q'_i]] \ge \Pr_{\nu_i}[v \in N^+_{D_{A_i}}[Q]] \ge 1/2$.
   - $v \in A_i$: $v$ is always 1-covered ($c = 1$). If $N^-_{D_{A_i}}[w] \subseteq M_{A_i}(v)$, then $\Pr_{\mu_i}[v \in Q'_i] = \Pr_{\nu_i}[Q \cap M_{A_i}(v) = \emptyset] \le 1 - \Pr_{\nu_i}[w \in N^+_{D_{A_i}}[Q]] \le 1/2$.
   - $v \in N^+_D(A_i)$: $v \notin Q'_i$ ($p = 0$). If $M_{A_i}(a) \subseteq N_{A_i}(v)$, then either $Q \cap M_{A_i}(a) = \emptyset$ ($a \in Q'_i \implies a \to v$) or $Q \cap N_{A_i}(v) \ne \emptyset$ ($Q$ 1-covers $v$), so $c = 1$. If $N^-_{D_{A_i}}[w] \subseteq N_{A_i}(v)$, then $Q$ 1-covers $v$ with probability $\ge 1/2$. If $M_{A_i}(a) \setminus N_{A_i}(v)$ has size $\le 1$ or a `HB+` half-blocker $c \in V(D_{A_i})$ avoiding $N_{A_i}(v)$, then the failure event $\{Q \cap N_{A_i}(v) = \emptyset \land Q \cap (M_{A_i}(a) \setminus N_{A_i}(v)) \ne \emptyset\}$ has probability $\le 1/2$ by the `HB+` lemma, so $c \ge 1/2$.
   - $v \in S_{A_i}$: $v \notin Q'_i$ ($p = 0$), and trivially $c \ge 0$.
3. **Convex Combination:** Taking $\mu = \sum_{i=1}^k \lambda_i \mu_i$ satisfies $\Pr_\mu[v \in Q] \le \sum_i \lambda_i p_{A_i}^{\mathrm{ub}}(v) \le 1/2$ and $\Pr_\mu[v \in N^+_D[Q]] \ge \sum_i \lambda_i c_{A_i}^{\mathrm{lb}}(v) \ge 1/2$ for all $v \in V(D)$. Digons, sinks, non-SC $D_{A_i}$, and empty $D_{A_i}$ are all handled without restriction. $\square$

**Exact Verification (`verify_all.py` `verify_suite2_thm2dp`):** **70/70** strict $(|M_i(a)| \ge 2,\; k \ge 3,\; \text{no } k \le 2)$ exact `Fraction` lifts pass (`S_i!=empty=69`, `non_unif_lam=66`, `digons=27`, `sinks=66`, `non_SC_Di=66`, `empty_Di=64`).

### 2.2 Exploratory Combined C++17 Screen on Oriented SC $\Delta^+ \le 3$, $\Delta^- \le 3$, and 3-Regular Digraphs

*(Note: `screen_d3_unified.cpp` uses floating-point simplex for fast exploratory screening over $N=2000$ / $N=500$ samples; exact `Fraction` certification is performed in `verify_all.py`.)*

| Family | $n$ | $N$ | L209 Thm 2.1 | Thm 2.D+ ($k \le 2$) | Thm 2.D+ (all $k$) | HB Serial-Star | Modular | **Combined** | Escapers (all SF-del, $\min d^{\pm}$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| Ori SC $\Delta^+ \le 3$ | 8 | 2000 | 96.8% | 95.3% | 96.5% | 7.8% | 1.1% | **99.0%** | 20 (`sf_del=20/20`, $\min d^+=1, \min d^-=1$) |
| Ori SC $\Delta^+ \le 3$ | 10 | 2000 | 96.8% | 69.8% | 81.9% | 5.0% | 0.5% | **98.9%** | 22 (`sf_del=22/22`, $\min d^+=1, \min d^-=1$) |
| Ori SC $\Delta^+ \le 3$ | 11 | 2000 | 96.1% | 50.5% | 71.2% | 4.4% | 0.5% | **98.9%** | 22 (`sf_del=22/22`, $\min d^+=1, \min d^-=1$) |
| Ori SC $\Delta^+ \le 3$ | 12 | 2000 | 95.8% | 38.2% | 62.7% | 3.6% | 0.3% | **98.2%** | 36 (`sf_del=36/36`, $\min d^+=1, \min d^-=1$) |
| Ori SC $\Delta^- \le 3$ | 8 | 2000 | 96.1% | 95.0% | 96.0% | 9.5% | 1.3% | **99.2%** | 17 (`sf_del=17/17`, $\min d^+=1, \min d^-=1$) |
| Ori SC $\Delta^- \le 3$ | 10 | 2000 | 96.7% | 72.7% | 82.8% | 4.9% | 0.5% | **99.0%** | 20 (`sf_del=20/20`, $\min d^+=1, \min d^-=1$) |
| Ori SC $\Delta^- \le 3$ | 11 | 2000 | 96.0% | 56.0% | 74.2% | 3.9% | 0.6% | **98.3%** | 34 (`sf_del=34/34`, $\min d^+=1, \min d^-=1$) |
| Ori SC $\Delta^- \le 3$ | 12 | 2000 | 94.5% | 45.0% | 67.4% | 2.5% | 0.5% | **97.2%** | 56 (`sf_del=56/56`, $\min d^+=1, \min d^-=1$) |
| 3-Reg Ori SC (circ. swaps) | 8 | 500 | 100.0% | 100.0% | 100.0% | 0.0% | 0.0% | **100.0%** | 0 |
| 3-Reg Ori SC (circ. swaps) | 9 | 500 | 100.0% | 100.0% | 100.0% | 0.0% | 0.0% | **100.0%** | 0 |
| 3-Reg Ori SC (circ. swaps) | 10 | 500 | 31.6% | 100.0% | 100.0% | 0.0% | 0.0% | **100.0%** | 0 |
| 3-Reg Ori SC (circ. swaps) | 11 | 500 | 20.8% | 100.0% | 100.0% | 0.0% | 0.0% | **100.0%** | 0 |
| 3-Reg Ori SC (circ. swaps) | 12 | 500 | 10.6% | 99.8% | 100.0% | 0.0% | 0.0% | **100.0%** | 0 |
| Paley $P_7$ (3-reg, $n=7$) | 7 | 1 | 0 | 0 | 0 | 0 | 0 | **0** | 1 (trivially has uniform JSS $1/7$) |

**Key Structural Observation (Escaper Anatomy):**
1. At $n=10 \dots 12$, `Thm 2.D+` dramatically outperforms `k <= 2` (`+12.1pp` to `+24.5pp` on $\Delta^{\pm} \le 3$), and completely seals **100.0%** of sampled 3-regular oriented SC digraphs for $n=8 \dots 12$ even where `L209 Thm 2.1` drops to 10.6%! (At $n=7$, $C_7(1,2,3)$ is sealed by `Thm 2.D+`, while Paley $P_7 = C_7(1,2,4)$ is the lone 7-vertex escaper.)
2. Every surviving $\Delta^{\pm} \le 3$ escaper ($100/100$ on $\Delta^+ \le 3$, $127/127$ on $\Delta^- \le 3$) has $\min d^+ = \min d^- = 1$ and admits a source-free deletion $D - k$. For example, `Escaper #1` ($n=8$, $\Delta^+ \le 3$) is the 10-arc sparse digraph `0->7, 1->5, 2->1, 3->0, 4->2, 5->3, 5->4, 6->4, 6->5, 7->6` — a long cycle with a chordless ear and girth 4 (no 3-cycles, so no `d^+=1` 3-cycle elimination, and `size <= 2` branches cannot cover the long cycles simultaneously).

---

## Target 3: $\Delta^+ \le 2$ Exhaustive Screen & Infinite Class Theorem 3.1

### 3.1 Exhaustive $\Delta^+ \le 2$ SC Screen (`screen_d2_exh.cpp`)

| Class | $n$ | Total Labeled SC Digraphs | Escapers (`Unified HB+ + Thm 2.D+ (|A|<=2) + SS + Mod`) |
|---|---:|---:|---:|
| General SC $\Delta^+ \le 2$ (arbitrary digons) | 2 | 1 | **0** |
| General SC $\Delta^+ \le 2$ (arbitrary digons) | 3 | 18 | **0** |
| General SC $\Delta^+ \le 2$ (arbitrary digons) | 4 | 651 | **0** |
| General SC $\Delta^+ \le 2$ (arbitrary digons) | 5 | 39,780 | **0** |
| Oriented SC $\Delta^+ \le 2$ | 3 | 2 | **0** |
| Oriented SC $\Delta^+ \le 2$ | 4 | 66 | **0** |
| Oriented SC $\Delta^+ \le 2$ | 5 | 4,398 | **0** |
| Oriented SC $\Delta^+ \le 2$ | 6 | 432,000 | **360** (1 isomorphism class: $E_6$) |

- **Unique $n=6$ Oriented SC $\Delta^+ \le 2$ Escaper $E_6$:** Arcs `0->1, 1->2, 2->3, 3->0, 3->4, 4->5, 5->2`. Its automorphism group has order 2 (swapping $0 \leftrightarrow 4,\; 1 \leftrightarrow 5$), giving $6!/2 = 360$ labeled copies — accounting for all 360 escapers! $E_6$ is bipartite with bipartition $A_1 = \{0,2,4\}$, $A_2 = \{1,3,5\}$, so it is immediately sealed by `Thm 2.D+` with $|A_i|=3$ (exact JSS `max_inc = 1/2, min_cov = 1`, verified in `verify_all.py`).
- **Larger $n$ ($\Delta^+ \le 2$):** Exploratory sampling on $n = 7, 8, 9, 10, 12$ shows hit rates of `96.9%`, `91.9%`, `86.2%`, `85.6%`, `81.0%` respectively; long-cycle/sparse $\Delta^+ \le 2$ digraphs escape `size <= 2` branches, so an unconditional $\Delta^+ \le 2$ JSS proof requires handling large independent branches (or a cycle-contraction / odd-ear reduction) beyond `size <= 2` local branches.

### 3.2 Unconditional Infinite Class Theorem 3.1 (Common-Blocker 3-Cycle Elimination)

**Theorem 3.1.** Let $\mathcal{C}_{\mathrm{CB3}}$ be the class of finite loopless source-free digraphs reducible to a $\mathrm{JSS}$-satisfying base (e.g., $C_3$, $K_2$, or any source-free digraph of order $\le 5$ with $\Delta^+ \le 2$) by iteratively deleting a vertex $k$ such that:
1. $H = D - k$ is source-free;
2. $A_k = N^-_D(k) \ne \emptyset$ and $B_k = N^+_D(k) \setminus A_k \subseteq N^-_H(A_k)$ (every non-digon out-neighbor of $k$ lies on a 3-cycle $k \to b \to a \to k$);
3. Either $|B_k| \le 1$, or there exists a **common blocker** $c_k \in V(H) \setminus B_k$ such that $N^-_H(c_k) \subseteq A_k$ and $B_k \subseteq N_H(c_k)$ (every $b \in B_k$ is adjacent to $c_k$ in $H$).

Then every $D \in \mathcal{C}_{\mathrm{CB3}}$ satisfies $\mathrm{JSS}(D)$ (and hence $\mathrm{SQK}(D)$).

**Proof.** Condition (2) gives $B_k \setminus M_k = \emptyset$, so the 2-reachability condition of Lane 209 Theorem 2.1 holds vacuously. Condition (3) implies that $U_k = N^-_H[c_k] \setminus A_k \subseteq \{c_k\}$ is disjoint from $B_k$ and adjacent to every $b \in B_k$, so $c_k$ is a direct `HB` (hence `HB+`) half-blocker for $B_k$ avoiding $A_k$. By Lane 209 Theorem 2.1, $\mathrm{JSS}(H) \implies \mathrm{JSS}(D)$, and induction closes the class. $\square$

**Constructive Exact Verification (`verify_all.py` `verify_suite3_target3`):** Verified on a 5-step purely oriented SC non-modular chain ($n = 5 \to 6 \to 7 \to 8 \to 9 \to 10$) with $|B_k| = 2$ at every step, lifting exact `Fraction` JSS distributions at every step.

---

## Reproducibility

```bash
python3 scratch/sqk-lane-audit-l209-unified-hb-and-kbranch-hb-d3/verify_all.py && git status --short
```

All 3 suites (6 exact integer / `Fraction` checks) exit `0`.
