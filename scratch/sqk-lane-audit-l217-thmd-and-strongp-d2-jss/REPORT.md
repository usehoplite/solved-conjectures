# SQK Lane 219 Report: Independent Audit of Lane 217, New JSS Reductions, and Deterministic Strong-P Lifting

**Directory:** `scratch/sqk-lane-audit-l217-thmd-and-strongp-d2-jss/`  
**Scope:** Scratch-only research and audit report (no tracked repository or Lean files modified).  
**Verifier:** `verify_all.py` (exact `fractions.Fraction` / integer arithmetic; exits 0 with 351 JSS lifts + 140 deterministic Strong-P lifts + 2 sharp refutations).

---

## 1. Executive Summary & Audit Verdicts

| Theorem / Target | Verdict | Key Finding | Exact Verification |
|---|---|---|---|
| **Theorem B+** ($L \ge 3$ subdivision contraction) | **CONFIRMED** (with cleaner unified proof) | Direct lifts for $L \in \{3,4,5\}$ and $L \to L-3$ induction hold unconditionally. Splitting $w \in Q$ into $B_1$ ($p \in N^+_{D'}[Q]$) and $B_0$ ($p \notin N^+_{D'}[Q]$) removes the $w \to p$ case split, fixes a subtle $w \not\to p$ co-occurrence edge case ($b_1 = c_2 = 1/2$), and sets $\beta = 0$ for $L=3$. | 71 exact `Fraction` lifts (incl. both adversarial $b_1=c_2=1/2$ cases, $p\to w$, $w\to p$, $d^-(w)=1$, $d^+(p)=1$, sinks, non-SC, $L=6$). |
| **Theorem C** (conditional $L=2$ contraction) | **CONFIRMED** | Exact condition $\exists v \in V(D')\setminus\{w\}$ with $N^-_{D'}[v] \subseteq (N^-_D[p]\setminus\{w\}) \cap N^\pm_{D'}(w)$ guarantees $a+c_1 \ge 1/2$ for both $v=p$ and $v\neq p$ (including $w \to p$ digons). Naive $L=2$ and $L=1$ contractions are sharply refuted. | 50 exact `Fraction` lifts ($v=p$: 24, $v\neq p$: 34, $w\to p$: 24) + 5-vertex OriSC $\Delta^\pm \le 2$ $L=2$ refutation + $C_3 \to C_4$ $L=1$ refutation. |
| **Theorem A+** (iterative-peeling isolated bridge) | **CONFIRMED** | Peeling sources $S = S_{\mathrm{cov}} \sqcup S_{\mathrm{add}}$ with $N^+(S_{\mathrm{add}}) \cap V(H) = \emptyset$ lifts unconditionally; peeled vertices automatically satisfy $N^-(S)\cap V(H)=\emptyset$. | 50 exact `Fraction` lifts covering `S_cov_only`, `S_add_only`, `both`, `digon`, `W_empty`, `A1_ge_2`, sinks, non-SC. |
| **Theorem D** (2-step non-isolated bridge, $A_2 \neq \emptyset$) | **CONFIRMED** | Both subcases (D1: $u_2 \to^{\le 2} u_1$ in $D[Z]$ with $A_2$ half-blocked; D2: $\exists v \in A_1$ half-blocking $A_2$) are sound. On $E_{11}$, lifting $Q$ alone 2-reaches $u_1, u_2, W$, yielding $p_\nu(u_1)=1/2-p_{11}$, $c_\nu(u_1)=1/2+p_{10} \ge 1/2$. | 70 exact `Fraction` lifts (D1: 35, D2: 35, $E_{11}>0$: 18, $\lvert A_1\rvert \ge 2$: 5, $\lvert A_2\rvert \ge 2$: 11). |
| **Theorem C+** (new: 4-cycle arc-reversal $L=2$) | **PROVED** | When $w \to p$ and $d^-_D(p) \ge 2$, reversing $w \to p$ to $p \to w$ in $D''$ restores $v=p$ as a valid witness. Unconditional deletion of $\{u_1,u_2\}$ is refuted by $\alpha_w + c_2 = 1$. | 30 exact `Fraction` lifts. |
| **Theorem A++** (new: coupled peeling) | **PROVED** | Allows $B = N^+(S_{\mathrm{add}}) \cap V(H) \neq \emptyset$ provided $A_1 \cup B$ is half-blocked in $H$ and ($u_2 \to^{\le 2} u_1$ or $B \subseteq N^-_H[A_1]$). | 30 exact `Fraction` lifts. |
| **Theorem D+** (new: peeling + $A_1 \perp A_2$) | **PROVED** | Combines Theorem D with iterative peeling $S = S_{\mathrm{cov}} \sqcup S_{\mathrm{add}}$ whenever $A_1 \perp A_2$ in $H$ (forcing $E_{11} = \emptyset$). | 20 exact `Fraction` lifts. |
| **Theorem E** (new: unconditional 3-ear deletion) | **PROVED** | Deleting a 3-ear $w \to u_1 \to u_2 \to u_3 \to w$ with $d^-_D(w) \ge 2$ lifts unconditionally; $L \ge 4$ ears already reduce via Theorem B+. | 30 exact `Fraction` lifts. |
| **Strong-P Lifting** | **PROVED (ALL)** | **Strong-P** (disjoint QKs $Q_1, Q_2$ with $N^+[Q_1]\cup N^+[Q_2]=V$) lifts **deterministically** (zero coins/LPs) under Sink-Deletion and Theorems A/A+/A++, B/B+, C/C+, D/D+, and E. | 140 constructive lifts (20 sink, 30 A-family, 30 B+, 20 C/C+, 20 D, 20 E). |

---

## 2. Preliminaries & Definitions

Let $D = (V, A)$ be a finite loopless source-free digraph ($d^-(v) \ge 1$ for all $v \in V$).
- A **quasi-kernel (QK)** $Q \subseteq V$ is an independent set ($A \cap (Q \times Q) = \emptyset$) such that $N^{++}[Q] = V$, where $N^+[Q] = Q \cup N^+(Q)$ and $N^{++}[Q] = N^+[N^+[Q]]$.
- A **Jointly Small-and-Short (JSS)** distribution $\mu \in \mathrm{JSS}(D)$ is a probability distribution over $\mathcal{QK}(D)$ satisfying $p_\mu(v) := \Pr_\mu[v \in Q] \le 1/2$ and $c_\mu(v) := \Pr_\mu[v \in N^+[Q]] \ge 1/2$ for every $v \in V$.
- A **Strong-P pair** $(Q_1, Q_2)$ is a pair of disjoint QKs of $D$ with $N^+[Q_1] \cup N^+[Q_2] = V$. Every Strong-P pair induces a JSS distribution $\frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$.
- A subset $A \subseteq V(H)$ is **half-blocked in $H$** if $\lvert A\rvert \le 1$ or there exists $x \in V(H)$ with $N^-_H[x] \subseteq \bigcap_{a \in A} N^\pm_H(a)$. If $A$ is half-blocked in $H$, then for every $\mu \in \mathrm{JSS}(H)$, $\Pr_\mu[Q \cap A \neq \emptyset] \le 1/2$ (when $\lvert A\rvert \ge 2$, $x \in N^+_H[Q]$ forces $Q \cap A = \emptyset$, so $\Pr[Q \cap A = \emptyset] \ge c_\mu(x) \ge 1/2$).

---

## 3. Target 1: Independent Audit of Lane 217

### 3.1 Theorem B+ (Unconditional $L$-Vertex Subdivision Contraction, $L \ge 3$)

**Statement.** Let $p \to u_1 \to \dots \to u_L \to w$ ($L \ge 3$) be a directed path in $D$ where $p \neq w$ and each $u_i$ has $d^-_D(u_i) = d^+_D(u_i) = 1$. Let $D' = D - \{u_1, \dots, u_L\} + (p \to w)$ (retaining $p \to w$ if already present). Then $D'$ is source-free, and $\mathrm{JSS}(D') \neq \emptyset \implies \mathrm{JSS}(D) \neq \emptyset$.

**Audit Finding (Unified Partition).**  
For $L \in \{3, 4, 5\}$, take any $\mu' \in \mathrm{JSS}(D')$. Note that $N^-_{D'}(p) = N^-_D(p)$ and $p \to w$ in $D'$ prevents $\{p, w\} \subseteq Q$. Partition $\mathrm{supp}(\mu')$ into five disjoint events without conditioning on whether $w \to p$ exists:
- $A$: $p \in Q$ (mass $a \le 1/2$),
- $B_1$: $w \in Q$ and $Q \cap N^-_D(p) \neq \emptyset$ (mass $b_1$),
- $B_0$: $w \in Q$ and $Q \cap N^-_D(p) = \emptyset$ (mass $b_0$),
- $C_1$: $p, w \notin Q$ and $Q \cap N^-_D(p) \neq \emptyset$ (mass $c_1$),
- $C_2$: $p, w \notin Q$ and $Q \cap N^-_D(p) = \emptyset$ (mass $c_2$).

*Why this matters:* Even when $w \not\to p$, a QK $Q$ can contain BOTH $w$ and some $x \in N^-_D(p) \setminus \{w\}$, giving $b_1 = 1/2, c_2 = 1/2$ (`Dp_adv2` in `verify_all.py`). Splitting $B$ into $B_1 \sqcup B_0$ handles $w \to p$ and $w \not\to p$ identically because $B_0 \cup C_2 = \{Q : p \notin N^+_{D'}[Q]\}$, giving the unconditional invariants:
```math
a \le \frac{1}{2}, \qquad b_1 + b_0 \le \frac{1}{2}, \qquad b_0 + c_2 = 1 - c_{\mu'}(p) \le \frac{1}{2}.
```
In every lift below, $u_L \in \tilde Q$ whenever $p \in Q$ (preserving $p \to w$ for $c_\nu(w) \ge c_{\mu'}(w) \ge 1/2$ and 2-reachability of $N^+_D(w)$), and on $C_1$ every lifted set 2-reaches $w$ (preserving $Q \cap N^-_D(p) \to p \to w$).

1. **Direct lift for $L = 3$:** Set $X = \max(0, b_1 + c_1 - \tfrac{1}{2})$, $\delta b_1 = \min(b_1, X)$, $\gamma c_1 = X - \delta b_1 = \max(0, c_1 - \tfrac{1}{2})$.
   - $A \mapsto Q \cup \{u_3\}$; $B_0, C_2 \mapsto Q \cup \{u_1\}$;
   - $B_1 \mapsto Q \cup \{u_2\}$ ($1-\delta$), $Q \cup \{u_1\}$ ($\delta$);
   - $C_1 \mapsto Q \cup \{u_2\}$ ($1-\gamma$), $Q \cup \{u_1, u_3\}$ ($\gamma$).
   - *Checks:* $p_\nu(u_1) = b_0 + c_2 + X \in [\tfrac{1}{2}-a, \tfrac{1}{2}]$ so $c_\nu(u_1) = a + p_\nu(u_1) \ge \tfrac{1}{2}$; $p_\nu(u_2) = b_1 + c_1 - X = \min(b_1+c_1, \tfrac{1}{2}) \le \tfrac{1}{2}$ and $c_\nu(u_2) = 1 - a \ge \tfrac{1}{2}$; $p_\nu(u_3) = a + \max(0, c_1 - \tfrac{1}{2}) \le \tfrac{1}{2}$; $c_\nu(u_3) = a + (1-\delta)b_1 + c_1 \ge \tfrac{1}{2}$ (if $X=0$ this is $c_{\mu'}(p) \ge \tfrac{1}{2}$; if $c_1 \ge \tfrac{1}{2}$ it is $\ge c_1$; if $X>0$ and $c_1 < \tfrac{1}{2}$ then $(1-\delta)b_1 = \tfrac{1}{2}-c_1$ giving $a+\tfrac{1}{2}$). Note $\beta = 0$ unconditionally.

2. **Direct lift for $L = 4$:** Set $X = \tfrac{1}{2} - b_0 - c_2 \in [0, b_1+c_1]$, $\delta b_1 = \min(b_1, X)$, $\gamma c_1 = X - \delta b_1$.
   - $A \mapsto Q \cup \{u_2, u_4\}$; $B_0, C_2 \mapsto Q \cup \{u_1, u_3\}$;
   - $B_1 \mapsto Q \cup \{u_2\}$ ($1-\delta$), $Q \cup \{u_1, u_3\}$ ($\delta$);
   - $C_1 \mapsto Q \cup \{u_2, u_4\}$ ($1-\gamma$), $Q \cup \{u_1, u_3\}$ ($\gamma$).
   - *Checks:* $p_\nu(u_1) = p_\nu(u_3) = b_0+c_2+X = \tfrac{1}{2}$; $p_\nu(u_2) = a + b_1 + c_1 - X = \tfrac{1}{2}$; $p_\nu(u_4) = a + (1-\gamma)c_1 \le p_\nu(u_2) = \tfrac{1}{2}$; $c_\nu(u_1) = a + \tfrac{1}{2}$, $c_\nu(u_2) = c_\nu(u_3) = 1$, $c_\nu(u_4) \ge p_\nu(u_3) = \tfrac{1}{2}$.

3. **Direct lift for $L = 5$:** Set $X = \tfrac{1}{2} - b_0 - c_2$, $\delta b_1 = \min(b_1, X)$, $g_{c1} = X - \delta b_1$, $Y = \max(0, \tfrac{1}{2} - a - b_0 - \delta b_1) \le g_{c1} + c_2$, $\gamma_2 c_1 = \min(g_{c1}, Y)$, $\gamma_1 c_1 = g_{c1} - \gamma_2 c_1$, $\beta c_2 = Y - \gamma_2 c_1$.
   - $A \mapsto Q \cup \{u_2, u_5\}$; $B_0 \mapsto Q \cup \{u_1, u_3\}$;
   - $B_1 \mapsto Q \cup \{u_2, u_4\}$ ($1-\delta$), $Q \cup \{u_1, u_3\}$ ($\delta$);
   - $C_1 \mapsto Q \cup \{u_2, u_4\}$ ($1-\gamma_1-\gamma_2$), $Q \cup \{u_1, u_4\}$ ($\gamma_1$), $Q \cup \{u_1, u_3, u_5\}$ ($\gamma_2$);
   - $C_2 \mapsto Q \cup \{u_1, u_4\}$ ($1-\beta$), $Q \cup \{u_1, u_3, u_5\}$ ($\beta$).
   - *Checks:* $p_\nu(u_1) = p_\nu(u_2) = \tfrac{1}{2}$; $p_\nu(u_3) = b_0 + \delta b_1 + Y = \max(b_0 + \delta b_1, \tfrac{1}{2}-a) \le \tfrac{1}{2}$; $p_\nu(u_4) = 1 - a - b_0 - \delta b_1 - Y = \min(1-a-b_0-\delta b_1, \tfrac{1}{2}) \le \tfrac{1}{2}$; $p_\nu(u_5) = a + Y = \max(a, \tfrac{1}{2}-b_0-\delta b_1) \le \tfrac{1}{2}$; $c_\nu(u_4) = 1-a \ge \tfrac{1}{2}$, $c_\nu(u_5) = 1 - b_0 - \delta b_1 \ge \tfrac{1}{2}$.

4. **Induction for $L \ge 6$:** Contract $(u_1, u_2, u_3)$ to $p \to u_4$ (note $p \neq u_4$ and $D_1 = D - \{u_1,u_2,u_3\} + (p \to u_4)$ is source-free with $L-3 \ge 3$ remaining internal vertices), then lift via the $L=3$ case.

**Edge cases verified:** Existing $p \to w$, digon $w \to p$, $d^-(w) = 1$, $d^+(p) = 1$, sinks, non-SC digraphs, and both adversarial $b_1 = c_2 = 1/2$ instances (`Dp_adv` with $w \to p$, `Dp_adv2` without $w \to p$).

---

### 3.2 Theorem C (Generalized Conditional $L=2$ Contraction) & Sharp Refutations

**Statement.** Let $p \to u_1 \to u_2 \to w$ ($p \neq w$) with $d^-_D(u_i) = d^+_D(u_i) = 1$, and $D' = D - \{u_1, u_2\} + (p \to w)$. If there exists $v \in V(D') \setminus \{w\}$ such that
```math
N^-_{D'}[v] \subseteq (N^-_D[p] \setminus \{w\}) \cap N^\pm_{D'}(w),
```
then $\mathrm{JSS}(D') \neq \emptyset \implies \mathrm{JSS}(D) \neq \emptyset$.

**Proof Check.** For any $\mu' \in \mathrm{JSS}(D')$, let $A = \{p \in Q\}$, $B = \{w \in Q\}$, $C_1 = \{p, w \notin Q,\ Q \cap (N^-_D(p) \setminus \{w\}) \neq \emptyset\}$, $C_2 = \text{rest}$. Whenever $v \in N^+_{D'}[Q]$, $Q \cap N^-_{D'}[v] \neq \emptyset$ forces $w \notin Q$ (via $N^\pm_{D'}(w)$) and $Q \cap (N^-_D[p] \setminus \{w\}) \neq \emptyset$, so $Q \in A \cup C_1$. Hence $a + c_1 \ge c_{\mu'}(v) \ge \tfrac{1}{2}$. Setting $\gamma c_1 = a + c_1 - \tfrac{1}{2} \in [0, c_1]$ and lifting $A \mapsto Q \cup \{u_2\}$, $B, C_2 \mapsto Q \cup \{u_1\}$, $C_1 \mapsto Q \cup \{u_1\}$ ($\gamma$) / $Q \cup \{u_2\}$ ($1-\gamma$) yields $p_\nu(u_1) = p_\nu(u_2) = \tfrac{1}{2}$, $c_\nu(u_1) = a + \tfrac{1}{2} \ge \tfrac{1}{2}$, $c_\nu(u_2) = 1$, and $c_\nu(w) \ge c_{\mu'}(w) \ge \tfrac{1}{2}$. Both $v=p$ (when $w \not\to p$) and $v \neq p$ (including $w \to p$ digons, since $w$ is excluded from $N^-_D[p]\setminus\{w\}$) work cleanly.

**Sharp Refutations Verified:**
- **Naive $L=2$ contraction:** On the 5-vertex purely oriented SC $\Delta^\pm \le 2$ digraph $D'$ with arcs $\{(0,1),(0,4),(1,3),(2,0),(3,2),(4,1),(4,2)\}$, the Strong-P / JSS distribution $\mu' = \tfrac{1}{2}\delta_{\{1,2\}} + \tfrac{1}{2}\delta_{\{3,4\}}$ has unique QK-lift $Q' \cup \{u_1\}$ on BOTH support elements when $(0,1)$ is subdivided into $0 \to 5 \to 6 \to 1$, forcing $p_\nu(5) = 1 > 1/2$.
- **Naive $L=1$ contraction:** Subdividing $(0,1)$ of $C_3$ to $C_4$ leaves $\{0\} \in \mathcal{QK}(C_3)$ with zero valid QK-lifts in $C_4$.

---

### 3.3 Theorem A+ (Iterative-Peeling Isolated-Bridge)

**Statement.** Let $u_1 \to u_2$ in $D$, $W = N^+_D(u_2) \setminus \{u_1\}$, $Z_0 = \{u_1, u_2\} \cup W$. Iteratively delete sources from $D - Z_0$ to obtain a non-empty maximal source-free induced subdigraph $H$ and peeled set $S = V(D) \setminus (Z_0 \cup V(H))$. Suppose:
1. $N^+_D(u_1) \cap V(H) = \emptyset$ and $N^-_D(u_2) \cap V(H) = \emptyset$;
2. $A_1 = N^-_D(u_1) \cap V(H)$ is non-empty and half-blocked in $H$;
3. Every $s \in S$ has an in-neighbor in $N^+_D(u_2)$ (so $u_2$ 2-reaches $S$);
4. $S = S_{\mathrm{cov}} \sqcup S_{\mathrm{add}}$ where $S_{\mathrm{add}}$ is independent in $D$, non-adjacent to $u_1$, satisfies $N^+_D(S_{\mathrm{add}}) \cap V(H) = \emptyset$, and every $s \in S_{\mathrm{cov}}$ has an in-neighbor in $\{u_1\} \cup S_{\mathrm{add}}$.

Then $\mathrm{JSS}(H) \neq \emptyset \implies \mathrm{JSS}(D) \neq \emptyset$.

**Proof Check.** Because $S$ is obtained by iterative source peeling from $D - Z_0$, $N^-_D(S) \cap V(H) = \emptyset$ holds automatically, so $S_{\mathrm{add}}$ has no arcs to or from $H$. Partition $\mathrm{supp}(\mu_H)$ into $E_2 = \{Q \cap A_1 \neq \emptyset\}$ (mass $a_2 \le \tfrac{1}{2}$), $E_1 = \{Q \cap A_1 = \emptyset,\ u_2 \to^{\le 2} u_1 \text{ or } Q \cap N^-_H(A_1) \neq \emptyset\}$ (mass $a_1$), and $E_0 = \text{rest}$. Picking any $a \in A_1$, $a \in N^+_H[Q] \implies Q \in E_2 \cup E_1$, so $a_2 + a_1 \ge \tfrac{1}{2}$. Setting $\theta a_1 = \tfrac{1}{2} - a_2$ and lifting $E_2 \mapsto Q \cup \{u_2\}$, $E_0 \mapsto Q \cup \{u_1\} \cup S_{\mathrm{add}}$, and $E_1$ via $\theta / (1-\theta)$ gives $p_\nu(u_2) = p_\nu(u_1) = p_\nu(s) = \tfrac{1}{2}$ ($s \in S_{\mathrm{add}}$), $p_\nu(w) = p_\nu(s') = 0$ ($w \in W, s' \in S_{\mathrm{cov}}$), and $c_\nu(v) \ge \tfrac{1}{2}$ for all $v \in V(D)$ (note arcs from $S_{\mathrm{cov}}$ to $H$ or to $S_{\mathrm{add}}$ do not affect independence since $S_{\mathrm{cov}}$ is never added to $\tilde Q$).

---

### 3.4 Theorem D (2-Step Non-Isolated Bridge with $A_2 \neq \emptyset$)

**Statement.** Let $u_1 \to u_2$, $W = N^+_D(u_2) \setminus \{u_1\}$, $Z = \{u_1, u_2\} \cup W$, $H = D - Z$ source-free, $N^+_D(u_1) \cap V(H) = \emptyset$, $A_1 = N^-_D(u_1) \cap V(H)$ non-empty and half-blocked in $H$, and $A_2 = N^-_D(u_2) \cap V(H) \neq \emptyset$. Suppose either:
- **(D1)** $u_2 \to^{\le 2} u_1$ in $D[Z]$ and $A_2$ is half-blocked in $H$, OR
- **(D2)** $\exists v \in A_1$ with $N^-_H[v] \subseteq \bigcap_{a \in A_2} N^\pm_H(a)$.

Then $\mathrm{JSS}(H) \neq \emptyset \implies \mathrm{JSS}(D) \neq \emptyset$.

**Proof Check.** Partition $\mathrm{supp}(\mu_H)$ into $E_{11}$ (hits $A_1, A_2$, mass $p_{11}$), $E_{10}$ (hits $A_1$ only, mass $p_{10}$), $E_{01}$ (hits $A_2$ only, mass $p_{01}$), $E_{00}^+$ (misses $A_1 \cup A_2$, and $u_2 \to^{\le 2} u_1$ or $Q \cap N^-_H(A_1) \neq \emptyset$, mass $p_{00}^+$), and $E_{00}^-$ (rest).
- $p_{10} \le p_{10} + p_{11} = \Pr[Q \cap A_1 \neq \emptyset] \le \tfrac{1}{2}$.
- In **(D1)**, $E_{00}^- = \emptyset$, so $p_{10} + p_{00}^+ = \Pr[Q \cap A_2 = \emptyset] \ge \tfrac{1}{2}$.
- In **(D2)**, $v \in N^+_H[Q] \implies Q \cap A_2 = \emptyset$ and $Q \cap N^-_H[v] \neq \emptyset \implies Q \in E_{10} \cup E_{00}^+$, so $p_{10} + p_{00}^+ \ge c_{\mu_H}(v) \ge \tfrac{1}{2}$.
- Lift $E_{11} \mapsto Q$ alone (independent; $A_1 \to u_1$ 1-covers $u_1$, $A_2 \to u_2 \to W$ 1-covers $u_2$ and 2-reaches $W$), $E_{10} \mapsto Q \cup \{u_2\}$, $E_{01}, E_{00}^- \mapsto Q \cup \{u_1\}$, and $E_{00}^+$ via $\theta = (\tfrac{1}{2} - p_{10})/p_{00}^+$.
- *Marginals:* $p_\nu(u_2) = \tfrac{1}{2}$, $p_\nu(u_1) = 1 - p_{11} - \tfrac{1}{2} = \tfrac{1}{2} - p_{11} \le \tfrac{1}{2}$, $c_\nu(u_1) = p_\nu(u_1) + (p_{10} + p_{11}) = \tfrac{1}{2} + p_{10} \ge \tfrac{1}{2}$ (disjoint events), $c_\nu(u_2) = \tfrac{1}{2} + (\tfrac{1}{2}-p_{11}) + p_{11} = 1$, and $c_\nu(w) \ge p_\nu(u_2) = \tfrac{1}{2}$ for all $w \in W$.

---

## 4. Target 2: 4-Cycle Subdivisions & New JSS Reductions

### 4.1 Why Unconditional Deletion of $\{u_1, u_2\}$ on a 4-Cycle Fails
Consider $p \to u_1 \to u_2 \to w \to p$ with $d^-(w) \ge 2$ and $H = D - \{u_1, u_2\}$. For any $\mu_H \in \mathrm{JSS}(H)$, $w \in Q$ (mass $\alpha_w$) blocks $u_2$ and does not 2-reach $u_2$, forcing $u_1 \in \tilde Q$; likewise $p \notin N^+_H[Q]$ (mass $c_2$) forces $u_1 \in \tilde Q$. Because $w \to p$ allows $w \in Q$ to 1-cover $p$, $\alpha_w$ and $c_2$ can BOTH equal $1/2$ (e.g., `Dp_adv`), forcing $p_\nu(u_1) \ge \alpha_w + c_2 = 1 > 1/2$.

### 4.2 Four New Unconditional/Generalized JSS Reductions

1. **Theorem C+ (Arc-Reversal 2-Vertex Subdivision Contraction):** Let $p \to u_1 \to u_2 \to w \to p$ ($p \neq w$) have $d^-(u_i) = d^+(u_i) = 1$ and $d^-_D(p) \ge 2$. Form $D'' = D - \{u_1, u_2\} - (w \to p) + (p \to w)$ (source-free since $d^-_D(p) \ge 2$). If $\exists v \in V(D'') \setminus \{w\}$ with $N^-_{D''}[v] \subseteq N^-_{D''}[p] \cap N^\pm_{D''}(w)$ (now allowing $v = p$ whenever $N^-_D(p)\setminus\{w\} \subseteq N^\pm_D(w)$), then $\mathrm{JSS}(D'') \neq \emptyset \implies \mathrm{JSS}(D) \neq \emptyset$.
   - *Proof:* In $D''$, $p \to w$ forbids $\{p, w\} \subseteq Q$, so restoring $w \to p$ in $D$ preserves independence of every $Q \in \mathcal{QK}(D'')$ and only strengthens 2-reachability and $c_\nu(p)$. The witness $v$ enforces $a + c_1 \ge \tfrac{1}{2}$, and the Theorem C fiberwise lift applies verbatim.

2. **Theorem A++ (Coupled-Peeling Isolated-Bridge):** Same setup as Theorem A+, except $B := N^+_D(S_{\mathrm{add}}) \cap V(H)$ may be non-empty provided: (i) $A_1 \cup B$ is half-blocked in $H$, and (ii) either $u_2 \to^{\le 2} u_1$ in $D[Z_0]$ or $B \subseteq N^-_H[A_1]$.
   - *Proof:* Replace $A_1$ by $A_1 \cup B$ in $E_2$ (so $a_2 = \Pr[Q \cap (A_1 \cup B) \neq \emptyset] \le \tfrac{1}{2}$). Condition (ii) ensures $Q \cup \{u_2\}$ still 2-reaches $u_1$ when $Q \cap B \neq \emptyset$; on $E_0, E_1$, $Q \cap (A_1 \cup B) = \emptyset$ ensures $Q \cup \{u_1\} \cup S_{\mathrm{add}}$ is independent.

3. **Theorem D+ (Non-Isolated Bridge with Iterative Peeling when $A_1 \perp A_2$):** Same setup as Theorem D with iterative source peeling $S = S_{\mathrm{cov}} \sqcup S_{\mathrm{add}}$ (as in Theorem A+), plus $A_1 \cap A_2 = \emptyset$ and every $a_1 \in A_1$ adjacent in $H$ to every $a_2 \in A_2$.
   - *Proof:* $A_1 \perp A_2$ forces $E_{11} = \emptyset$ ($p_{11} = 0$), so every lift adds either $u_2$ (mass $1/2$, 2-reaching $S$) or $\{u_1\} \cup S_{\mathrm{add}}$ (mass $1/2$, 1-covering $S$).

4. **Theorem E (Unconditional 3-Ear Deletion):** Let $w \to u_1 \to u_2 \to u_3 \to w$ be a 4-cycle where $u_1, u_2, u_3$ are $(1,1)$-vertices and $d^-_D(w) \ge 2$. Let $H = D - \{u_1, u_2, u_3\}$ (source-free). Then $\mathrm{JSS}(H) \neq \emptyset \implies \mathrm{JSS}(D) \neq \emptyset$. (For any $L$-ear with $L \ge 4$, $w \to u_1 \to u_2 \to u_3 \to u_4$ has $w \neq u_4$ and already reduces via Theorem B+.)
   - *Proof:* Partition $\mathrm{supp}(\mu_H)$ into $E_w = \{w \in Q\}$ (mass $\alpha \le \tfrac{1}{2}$), $E_0 = \{w \notin N^+_H[Q]\}$ (mass $\beta_0 \le \tfrac{1}{2}$), and $E_1 = \{w \notin Q,\ Q \cap N^-_H(w) \neq \emptyset\}$ (mass $\beta_1$). Set $\gamma \beta_1 = \tfrac{1}{2} - \beta_0 \in [0, \beta_1]$. Lift $E_w \mapsto Q \cup \{u_2\}$, $E_0 \mapsto Q \cup \{u_1, u_3\}$, and $E_1$ via $(1-\gamma) / \gamma$. Then $p_\nu(u_1) = p_\nu(u_2) = p_\nu(u_3) = \tfrac{1}{2}$, $c_\nu(u_1) = \alpha + \tfrac{1}{2}$, $c_\nu(u_2) = c_\nu(u_3) = 1$.

### 4.3 Exploratory C++17 Screening Results (`timeout 20s`, 2000 sampled OriSC digraphs per $n$)

*Note:* These are sampled exploratory measurements (seed `42`, `explore_escapers.cpp`), not exhaustive certifications.

| Class & Order | L217 Baseline (PD-cyc + A+ + D + B/C) | + New (C+, A++, D+, E) | Delta | Individual Hits [C+, A++, D+, E] |
|---|---:|---:|---:|---|
| OriSC $\Delta^+ \le 2$, $n=7$ | 918/2000 (45.9%) | 960/2000 (48.0%) | +2.1% | [39, 671, 9, 20] |
| OriSC $\Delta^+ \le 2$, $n=8$ | 947/2000 (47.4%) | 997/2000 (49.9%) | +2.5% | [33, 838, 9, 21] |
| OriSC $\Delta^+ \le 2$, $n=9$ | 989/2000 (49.5%) | 1033/2000 (51.6%) | +2.1% | [17, 917, 6, 19] |
| OriSC $\Delta^+ \le 2$, $n=10$ | 1028/2000 (51.4%) | 1071/2000 (53.5%) | +2.1% | [11, 956, 2, 16] |
| OriSC $\Delta^+ \le 2$, $n=11$ | 1069/2000 (53.5%) | 1104/2000 (55.2%) | +1.7% | [12, 985, 5, 13] |
| OriSC $\Delta^+ \le 2$, $n=12$ | 1069/2000 (53.5%) | 1103/2000 (55.1%) | +1.6% | [6, 1013, 2, 9] |
| OriSC $\Delta^\pm \le 3$, $n=8$ | 639/2000 (31.9%) | 696/2000 (34.8%) | +2.9% | [8, 503, 35, 3] |
| OriSC $\Delta^\pm \le 3$, $n=9$ | 644/2000 (32.2%) | 696/2000 (34.8%) | +2.6% | [8, 529, 31, 2] |
| OriSC $\Delta^\pm \le 3$, $n=10$ | 683/2000 (34.1%) | 738/2000 (36.9%) | +2.8% | [13, 577, 25, 2] |
| OriSC $\Delta^\pm \le 3$, $n=11$ | 697/2000 (34.9%) | 734/2000 (36.7%) | +1.8% | [8, 589, 16, 2] |
| OriSC $\Delta^\pm \le 3$, $n=12$ | 738/2000 (36.9%) | 766/2000 (38.3%) | +1.4% | [7, 615, 17, 0] |

---

## 5. Target 3: Deterministic Strong-P Lifting (Zero Coins / Zero LPs)

**Theorem (Deterministic Strong-P Lifting).** Let $(Q_1, Q_2)$ be a Strong-P pair in the reduced digraph. Then a Strong-P pair $(\tilde Q_1, \tilde Q_2)$ in $D$ exists deterministically under every reduction below (ideal for Lean formalization since no probability spaces or LP/Farkas duals are needed):

1. **Sink-Deletion** ($s$ sink, $H = D - s$): Pick $a \in N^-_D(s)$; swap so $a \in N^+_H[Q_1]$. Return $(Q_1, Q_2)$ if $Q_2 \cap N^-_D(s) \neq \emptyset$, else $(Q_1, Q_2 \cup \{s\})$.
2. **Theorem A / A+ / A++:** Since $A_1 \cup B$ is half-blocked in $H$, at most one of $Q_1, Q_2$ hits $A_1 \cup B$. Put that one in $Q_1$ (if neither hits $A_1 \cup B$, pick $a \in A_1$ and put the one 1-covering $a$ in $Q_1$). Return $(Q_1 \cup \{u_2\},\ Q_2 \cup \{u_1\} \cup S_{\mathrm{add}})$.
3. **Theorem D / D+:** Since $p_{10} + p_{00}^+ \ge 1/2$ on $\tfrac{1}{2}\delta_{Q_1} + \tfrac{1}{2}\delta_{Q_2}$, at least one of $Q_1, Q_2$ is in $E_{10} \cup E_{00}^+$, and at most one meets $A_1$. Swap so $Q_1 \in E_{10}$ if either is in $E_{10}$, else so $Q_1 \in E_{00}^+$. Then $Q_2 \notin E_{10}$; return $(Q_1 \cup \{u_2\}, Q_2)$ if $Q_2 \in E_{11}$ (only possible when $S_{\mathrm{add}} = \emptyset$), else $(Q_1 \cup \{u_2\},\ Q_2 \cup \{u_1\} \cup S_{\mathrm{add}})$.
4. **Theorem B / B+ ($L \in \{3, 4, 5\}$ and $L \to L-3$ induction):** Classify $Q_1, Q_2$ by $\{A, B_1, B_0, C_1, C_2\}$ (ordered $A < B_1 < B_0 < C_1 < C_2$, swap so $e_1 \le e_2$). Since $p \in N^+_{D'}[Q_1] \cup N^+_{D'}[Q_2]$ and $Q_1 \cap Q_2 = \emptyset$, at least one is in $\{A, B_1, C_1\}$ and at most one is in $\{A\}$ or $\{B_1, B_0\}$. The complete case table (verified exhaustively for independence, 2-reachability, disjointness, and 1-coverage):
   - **$L = 3$:** $(A,B_1)/(A,B_0)/(A,C_2) \mapsto (+u_3, +u_1)$; $(A,C_1) \mapsto (+u_3, +u_2)$; $(B_1,C_2) \mapsto (+u_2, +u_1)$; $(B_1,C_1)/(B_0,C_1) \mapsto (+u_1, +u_2)$; $(C_1,C_1) \mapsto (+u_2, +\{u_1,u_3\})$; $(C_1,C_2) \mapsto (+u_2, +u_1)$.
   - **$L = 4$:** $(A,*)/(C_1,C_1)/(C_1,C_2) \mapsto (+\{u_2,u_4\}, +\{u_1,u_3\})$; $(B_1,C_1)/(B_1,C_2) \mapsto (+u_2, +\{u_1,u_3\})$; $(B_0,C_1) \mapsto (+\{u_1,u_3\}, +\{u_2,u_4\})$.
   - **$L = 5$:** $(A,B_1)/(A,B_0) \mapsto (+\{u_2,u_5\}, +\{u_1,u_3\})$; $(A,C_1)/(A,C_2) \mapsto (+\{u_2,u_5\}, +\{u_1,u_4\})$; $(B_1,C_1)/(B_1,C_2)/(C_1,C_1)/(C_1,C_2) \mapsto (+\{u_2,u_4\}, +\{u_1,u_3,u_5\})$; $(B_0,C_1) \mapsto (+\{u_1,u_3\}, +\{u_2,u_4\})$.
5. **Theorem C / C+ ($L = 2$):** Witness $v$ forces at least one of $Q_1, Q_2$ into $\{A, C_1\}$. Ordered $A < B < C_1 < C_2$: $(A,B)/(A,C_1)/(A,C_2)/(C_1,C_2) \mapsto (+u_2, +u_1)$; $(B,C_1)/(C_1,C_1) \mapsto (+u_1, +u_2)$.
6. **Theorem E (3-ear):** Swap so $w \in Q_1$ if $w \in Q_2$, else so $w \in N^+_H[Q_1]$. Then $w \in N^+_H[Q_1]$ and $w \notin Q_2$; return $(Q_1 \cup \{u_2\},\ Q_2 \cup \{u_1, u_3\})$.

---

## 6. Reproducible Commands & Verification Receipts

```bash
python3 scratch/sqk-lane-audit-l217-thmd-and-strongp-d2-jss/verify_all.py
g++ -O3 -std=c++17 scratch/sqk-lane-audit-l217-thmd-and-strongp-d2-jss/explore_escapers.cpp -o /tmp/explore_escapers && timeout 20s /tmp/explore_escapers
```
- `verify_all.py` exited `0`: 351 exact `Fraction` JSS lifts + 140 deterministic Strong-P lifts + 2 sharp refutations.
- `git status --short` confirms zero tracked repository or Lean files modified.
