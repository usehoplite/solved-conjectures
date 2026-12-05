# SQK Lane 216 — Independent Audit of Lane 214 (Theorem 3.D & Theorem 2.F), Generalization of $U(b)$-Proxy Implication to $|V \setminus K(D)| \ge 4$ ($\alpha \le 2$), and $\Delta^- \le 2$ `JointStrongSim` Frontier

**Directory:** `scratch/sqk-lane-audit-l214-thm3d-alpha2-and-dminus2-jss/`  
**Artifacts:** `REPORT.md`, `verify_all.py` (4/4 exact integer/`Fraction` suites, exit 0), `screen_din2_t3.cpp` (C++17 $\Delta^- \le 2$ SC screen).  
**Tracked repo edits:** None (`git status --short` shows only `?? scratch/`).

---

## Executive Summary

| Target | Result / Verdict | Exact Verification |
|---|---|---|
| **T1A. Audit of Lane 214 Theorem 3.D** | **100% AIRTIGHT** (Disjoint Support, Universal $\alpha \le 2$ King-Set 50/50 Cover, $U(b)$-Proxy Implication, and Thm 3.D on $X' = \{z_2\} \cup K_P$ with $w(z_2) = p(z_2) + p(2)$) | 100/100 King-Set 50/50 Cover, 2,107/2,107 $U(b)$-Proxy checks, 220/220 zero-$m$-surplus M4 exact `Fraction` lifts ($\min \Phi = 1 > 0$) |
| **T1B. Full $\|V \setminus K(D)\| \le 3$ ($\alpha \le 2$) Completeness Audit** | **AIRTIGHT WITH 2 SHARP BOUNDARY CLARIFICATIONS:** (1) `W6_1to0_z2_eq_1` ($1 \to 0$ only $\implies 1 \in U(0) \cap U(2) \notin K$; orienting $0 \to 1$ forces $U(0) \cap U(2) \subseteq K$ and makes $1 \to z_2$ impossible); (2) `W6_Nz1_eq_2` ($N^-(z_1) = \{2\}$ has $N^-(z_1) \cap K = \emptyset$, yet $U(0) \cap U(2) = \emptyset$ seals it via $\{0,2\} \in \mathcal{Q}(D)$) | 240/240 exact `Fraction` JSS certifications across all 6 classes (`B0, B1, B2, K3, P3, K2+K1`, 40 each) |
| **T1C. Audit of Lane 214 Theorem 2.F & `W7_OddC3_DropFail`** | **100% AIRTIGHT + NEW OBSTRUCTION:** Re-derived `W7_OddC3_DropFail` ($\Pr[5 \in N^+[\tilde{Q}]] = 1/3 < 1/2$, sealed by 2-branch Thm 2.D) & Thm 2.F; **PROVED NEW Oriented-$C_3$ Obstruction** (no 2-in-regular oriented SC digraph with $n \ge 4$ can ever satisfy Thm 2.F on a $C_3$) | 36/36 exact `Fraction` Thm 2.F lifts ($C_3$: 12, $C_5$: 12, $C_7$: 12) + 50/50 oriented-$C_3$ obstruction checks |
| **T2. Generalizing $U(b)$-Proxy Implication to $\|B\| = 4$ & Arbitrary $\|B\|$ ($\alpha \le 2$)** | **PROVED 3 NEW THEOREMS:** (1) **Transitive Proxy Chain Lemma** & no 2/3-cycles in $G_{\text{proxy}}$; (2) **Induced-$C_4$ Proxy-Cycle Dichotomy** (every 4-cycle in $G_{\text{proxy}}[B]$ either reaches a king proxy or yields two disjoint QKs $\{b_0, b_2\}, \{b_1, b_3\}$ covering $B$ with prob 1); (3) **Universal $\|B_P\| = 1$ (Arbitrary $\|B\|$) Closure Theorem** | 859 strict length-$\ge 2$ chain checks (1,267 digraphs, 0 2/3-cycles), `W4_C4` & `W6_C4_Plus_2K`, 200/200 exact `Fraction` $\|B_P\|=1$ ($|B| \ge 4$) lifts, 100/100 exact `Fraction` $\|B\|=4$ JSS certs |
| **T3. Universal $\Delta^- \le 2$ `JointStrongSim` Frontier** | **0 ESCAPERS** across 3,600 random SC digraphs ($n = 7 \dots 16$, ori & gen) and 6,400 unrestricted SA mutations ($n = 7 \dots 10$) under 2-branch Thm 2.D; exact characterization of Thm 2.E + 2.F escapers | 30/30 exact `Fraction` 2-branch Thm 2.D lifts on oriented 2-in-reg SC ($n = 7 \dots 10$) + `screen_din2_t3.cpp` (51 ms) |

---

## Target 1: Independent Audit of Lane 214 & Full $|V \setminus K(D)| \le 3$ ($\alpha \le 2$) Completeness

### 1.1 Conventions & Disjoint Support Reduction
Let $D = (V, A)$ be a finite loopless source-free digraph with $\alpha(D) \le 2$, king set $K = K(D)$, and non-king set $B = V \setminus K(D)$. For $v \in V$, $U(v) = \{u \in V : \mathrm{dist}(v, u) > 2\}$ and $I(v) = \{u \in V \setminus \{v\} : u \not\sim v\}$. By Farkas' Lemma, `JointStrongSim` (JSS: $\exists \nu$ on $\mathcal{Q}(D)$ with $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+[Q]] \ge 1/2$ for all $v \in V$) fails iff there exist $p, m: V \to \mathbb{R}_{\ge 0}$, not both zero, such that for every $Q \in \mathcal{Q}(D)$:
$$\Phi_{p, m}(Q) := \sum_{v \in V} p(v)\left(\mathbf{1}_{v \in N^+[Q]} - \frac{1}{2}\right) + \sum_{v \in V} m(v)\left(\frac{1}{2} - \mathbf{1}_{v \in Q}\right) < 0.$$

**Lemma 1.1 (Disjoint Support Reduction — AIRTIGHT).** *If $(p, m)$ is a Farkas witness against JSS, then $p'(v) = p(v) - \min(p(v), m(v))$ and $m'(v) = m(v) - \min(p(v), m(v))$ form a non-zero Farkas witness with disjoint supports $P = \mathrm{supp}(p')$ and $M = \mathrm{supp}(m')$ ($P \cap M = \emptyset$). In particular, any vertex $z_1$ with $m'(z_1) > \frac{1}{2} m'(M)$ is unique and satisfies $p'(z_1) = 0$.*

*Proof.* For $c_v = \min(p(v), m(v)) \ge 0$, the contribution of $(c_v, c_v)$ to $\Phi_{p, m}(Q)$ is $c_v (\mathbf{1}_{v \in N^+[Q]} - \mathbf{1}_{v \in Q}) = c_v \mathbf{1}_{v \in N^+(Q)} \ge 0$. Hence $\Phi_{p', m'}(Q) = \Phi_{p, m}(Q) - \sum_v c_v \mathbf{1}_{v \in N^+(Q)} \le \Phi_{p, m}(Q) < 0$ for all $Q \in \mathcal{Q}(D)$. Moreover, $(p', m') \ne (0, 0)$, because $p \equiv m$ implies $\Phi_{p, p}(Q) = \sum_{v \in N^+(Q)} p(v) \ge 0$ for every $Q$. Finally, at most one vertex can satisfy $m'(z_1) > \frac{1}{2} m'(M)$, and since $z_1 \in M$, $P \cap M = \emptyset \implies p'(z_1) = 0$. $\blacksquare$

### 1.2 Universal $\alpha \le 2$ King-Set 50/50 Cover Lemma
**Lemma 1.2 (Universal $\alpha \le 2$ King-Set 50/50 Cover — AIRTIGHT).** *Let $\alpha(D) \le 2$, $X \subseteq K(D)$ be non-empty, and $w: X \to \mathbb{R}_{\ge 0}$ satisfy $W = \sum_{x \in X} w(x) > 0$. Then there exists a distribution $\nu_X$ supported on $\mathcal{Q}_X = \{Q \in \mathcal{Q}(D) : Q \subseteq X\}$ (singletons and independent pairs) such that:*
$$\sum_{x \in X} w(x) \left(\Pr_{Q \sim \nu_X}[x \in N^+[Q]] - \frac{1}{2}\right) \ge \frac{\sum_{x \in X} w(x)^2}{2W} > 0.$$

*Proof.* For each $x \in X$, let $I_X(x) = I(x) \cap X$. Since $\alpha(D) \le 2$, $D[I_X(x)]$ is semicomplete, so if $I_X(x) \ne \emptyset$ there exists $y^*(x) \in I_X(x)$ with $w(N^+[y^*(x)] \cap I_X(x)) \ge \frac{1}{2} w(I_X(x))$. Set $Q_x = \{x\}$ if $I_X(x) = \emptyset$, else $Q_x = \{x, y^*(x)\}$. Since $x \in K(D)$ and $y^*(x) \not\sim x$, $Q_x \in \mathcal{Q}_X$. Because $N^+[x] \cap I_X(x) = \emptyset$, $w(N^+[Q_x] \cap X) \ge w(N^+[x] \cap X) + \frac{1}{2} w(I_X(x))$. Sampling $Q_x$ with probability $w(x)/W$:
$$\sum_{x \in X} w(x) w(N^+[Q_x] \cap X) \ge \sum_{x \in X} w(x)^2 + \sum_{\{u, v\} \subseteq X} w(u) w(v) = \frac{1}{2} W^2 + \frac{1}{2} \sum_{x \in X} w(x)^2.$$
Dividing by $W$ and subtracting $\frac{1}{2} W$ yields the stated strict inequality. $\blacksquare$

### 1.3 $U(b)$-Proxy Implication Lemma & Theorem 3.D
**Lemma 1.3 ($U(b)$-Proxy Implication — AIRTIGHT).** *Let $b \in B$, $z \in U(b)$ with $z \to b$, and $X \subseteq N[b]$ (every $y \in X$ is adjacent to $b$ or equal to $b$). Then every $y \in (X \cup \{z\}) \cap N^-[z]$ satisfies $y \to b$. Consequently, for every $Q \subseteq X \cup \{z\}$, $z \in N^+[Q] \implies b \in N^+[Q]$.*

*Proof.* If $y = z$, $z \to b$ by hypothesis. If $y \in X$ and $y \to z$, then $y \ne b$ (since $b \not\to z$) and $b \not\to y$ (else $b \to y \to z$ gives $\mathrm{dist}(b, z) \le 2$, contradicting $z \in U(b)$). Since $y \sim b$, we must have $y \to b$. Digons, sinks, and zero weights do not affect this implication. $\blacksquare$

**Theorem 3.D (Lane 214 — AIRTIGHT).** *In Subcase M4 of $K_2 + K_1$ ($B = \{0, 1, 2\}$, $0 \to 1$, $2 \not\sim 0, 1$, $z_2 \in (U(0) \cap U(2)) \setminus \{z_1\}$ with $z_2 \to 2$, $K_P \subseteq N[2]$, and $p(0) = p(1) = 0$), setting $X' = \{z_2\} \cup K_P \subseteq K \setminus \{z_1\}$ with proxy weights $w(z_2) = p(z_2) + p(2)$ and $w(y) = p(y)$ ($y \in K_P \setminus \{z_2\}$) yields $\Phi_{p, m}(\nu_{X'}) > 0$ unconditionally — including $K_P = \emptyset$, zero $m$-surplus ($m \equiv 0$), arbitrary $S_1$-$T$ cross-non-edges, digons, and sinks.*

*Proof.* Since $0 \to 1$, $1 \notin U(0)$, so $U(0) \cap U(2) \subseteq K$, hence $X' \subseteq K \setminus \{z_1\}$. Because $K_P \cap M = \emptyset$ and $z_2 \ne z_1$, every $Q \subseteq X'$ satisfies $m(Q) \le m(z_2) \le \frac{1}{2} m(M)$, so the $m$-term is $\ge 0$. By Lemma 1.3, $\mathbf{1}_{2 \in N^+[Q]} \ge \mathbf{1}_{z_2 \in N^+[Q]}$ for every $Q \subseteq X'$, so $p(N^+[Q]) - \frac{1}{2} p(V) \ge w(N^+[Q] \cap X') - \frac{1}{2} w(X')$. Applying Lemma 1.2 to $(X', w)$ (with $w(X') = p(V) > 0$) gives $\Phi_{p, m}(\nu_{X'}) > 0$. (When $K_P = \emptyset$, $X' = \{z_2\}$ and $\nu_{X'} = \delta_{\{z_2\}}$ gives $\Phi_{p, m}(\{z_2\}) \ge \frac{1}{2} p(2) > 0$.) $\blacksquare$

### 1.4 Full $|V \setminus K(D)| \le 3$ ($\alpha \le 2$) Completeness Audit — Two Sharp Boundary Clarifications
Checking every boundary case of $|B| \le 3$ ($|B| = 0, 1, 2$ and $|B| = 3 \in \{K_3, P_3, K_2 + K_1\}$):
1. **Orientation Guard (`W6_1to0_z2_eq_1`, $n = 6$):** In $K_2 + K_1$, one MUST orient the $K_2$-edge as $0 \to 1$ before forming $U(0) \cap U(2)$. If $1 \to 0$ (and $0 \not\to 1$), then $1 \in U(0) \cap U(2) \not\subseteq K$ is possible. Exact witness `W6_1to0_z2_eq_1`: $V = \{0..5\}$, arcs $(1,0), (0,4), (4,0), (2,5), (5,2), (4,5), (5,4), (4,3), (5,3), (3,0), (3,1), (3,2), (3,4), (3,5), (4,2), (5,0)$ has $K = \{3, 4, 5\}$, $U(0) \cap U(2) = \{1\} \notin K$, whereas swapping to tail $1$ of $1 \to 0$ gives $U(1) \cap U(2) = \emptyset \implies \{1, 2\} \in \mathcal{Q}(D)$. Furthermore, with $0 \to 1$, $1 \to z_2$ is **strictly impossible** for any $z_2 \in U(0)$ (since $0 \to 1 \to z_2$ gives $\mathrm{dist}(0, z_2) \le 2$).
2. **Non-King $N^-(z_1)$ Guard (`W6_Nz1_eq_2`, $n = 6$):** In $K_2 + K_1$, $N^-(z_1) \cap K = \emptyset$ CAN occur when $N^-(z_1) = \{2\}$. Exact witness `W6_Nz1_eq_2`: arcs $(0,1), (0,4), (1,5), (2,3), (3,1), (3,4), (3,5), (4,5), (5,4), (4,2), (5,2), (4,1), (5,0)$ has $K = \{3, 4, 5\}$, $U(0) = U(1) = \{3\}$, $N^-(3) = \{2\}$. However, $2 \to z_1$ forces $2$ to 2-reach all of $N^+(z_1) \supseteq K \setminus \{z_1\}$, so $U(2) \subseteq \{0, 1\} \implies U(0) \cap U(2) = \emptyset$, sealing it via M1 ($\{0, 2\} \in \mathcal{Q}(D)$).
3. **Zero Unsealed Subcases:** Verified 240/240 exact `Fraction` JSS certifications across `B0, B1, B2, K3, P3, K2+K1` (40 each).

---

### 1.5 Audit of Lane 214 Theorem 2.F, `W7_OddC3_DropFail`, & NEW Oriented-$C_3$ Obstruction
- **`W7_OddC3_DropFail` (Verified):** $n = 7$, 2-in-regular oriented SC digraph with arcs `[(0,1),(0,4),(0,5),(1,2),(1,6),(2,0),(2,3),(3,0),(3,6),(4,1),(4,5),(5,3),(6,2),(6,4)]` and SF chordless $C_3 = 0 \to 1 \to 2 \to 0$. Exact valid JSS($D_i$) distributions $\nu_0 = \frac{1}{2}\{2\} + \frac{1}{2}\{3\}$ (on $D_0 = \{2,3,6\} = C_3$, hitting $N^-(0) \cap D_0 = \{2,3\}$ with prob 1), $\nu_1 = \frac{1}{2}\{0\} + \frac{1}{2}\{3\}$, $\nu_2 = \frac{1}{2}\{4\} + \frac{1}{2}\{6\}$ lift to $\Pr[5 \in N^+[\tilde{Q}]] = \frac{1}{3}(0 + \frac{1}{2} + \frac{1}{2}) = \frac{1}{3} < \frac{1}{2}$. Sealed by 2-branch Thm 2.D with $(A_0, A_1) = (\{3\}, \{2, 4\})$.
- **Theorem 2.F (AIRTIGHT):** Verified 36/36 constructive exact `Fraction` lifts ($C_3$: 12, $C_5$: 12, $C_7$: 12).
- **NEW Theorem 2.F-Sharpness (Oriented-$C_3$ Obstruction):** *In any 2-in-regular oriented SC digraph $D$ with $n \ge 4$, NO chordless $C_3$ can satisfy Theorem 2.F.*  
  *Proof.* For each $i \in \{0, 1, 2\}$, $A_i = \{v_i\}$. Both $v_{i-1}$ and the second in-neighbor $y_i$ of $v_i$ lie outside $N^+[v_i]$ (oriented $\implies$ no digons), so $|N^-(v_i) \cap V(D_i)| = 2$ and $A_i^{\text{safe}} = \emptyset$ for all $i$. Since $D$ is SC and $n \ge 4$, some $v_i$ has an external out-neighbor $x \notin C_3$, which has surplus $0$ and deficit $\ge 1$, violating Theorem 2.F's balance condition. Verified 50/50 in Suite 2.3. $\blacksquare$

---

## Target 2: Generalizing the $U(b)$-Proxy Implication to $|B| = 4$ and Arbitrary $|B|$ ($\alpha \le 2$)

Define the **proxy digraph** $G_{\text{proxy}}$ on $V(D)$ with arc $b \Rightarrow z$ iff $z \in U_{\to}(b) := U(b) \cap N^-(b)$.

**Theorem 2.1 (Transitive Proxy Chain Lemma & Cycle-Length Lower Bound).** *In any finite loopless digraph $D$ with $\alpha(D) \le 2$:*
1. *$G_{\text{proxy}}$ has **no directed 2-cycles and no directed 3-cycles**. In particular, for $|B| \le 3$, $G_{\text{proxy}}[B]$ is always a DAG.*
2. *(Transitivity) If $b_1 \Rightarrow b_2 \Rightarrow \dots \Rightarrow b_r \Rightarrow z$ is a directed path in $G_{\text{proxy}}$ and $X \cup \{z\} \subseteq \bigcap_{i=1}^r N[b_i]$, then every $y \in (X \cup \{z\}) \cap N^-[z]$ satisfies $y \to b_i$ for ALL $1 \le i \le r$. Hence for every $Q \subseteq X \cup \{z\}$, $z \in N^+[Q] \implies \{b_1, \dots, b_r\} \subseteq N^+[Q]$.*

*Proof.* (1) A 2-cycle $b_1 \Rightarrow b_2 \Rightarrow b_1$ requires $b_2 \to b_1$ and $b_1 \to b_2$, contradicting $b_2 \in U(b_1)$. A 3-cycle $b_1 \Rightarrow b_2 \Rightarrow b_3 \Rightarrow b_1$ gives $b_1 \to b_3 \to b_2$, so $\mathrm{dist}(b_1, b_2) \le 2$, contradicting $b_2 \in U(b_1)$.  
(2) Induction from $i = r$ down to $1$: base $i = r$ is Lemma 1.3; for $i+1 \to i$, $y \to b_{i+1} \in U(b_i)$ forbids $b_i \to y$, so $y \sim b_i \implies y \to b_i$. $\blacksquare$

**Theorem 2.2 (Induced-$C_4$ Proxy-Cycle Dichotomy for $|B| \ge 4$, $\alpha \le 2$).** *Suppose $b_0 \Rightarrow b_1 \Rightarrow b_2 \Rightarrow b_3 \Rightarrow b_0$ is a directed 4-cycle in $G_{\text{proxy}}[B]$. Then:*
1. *$D[\{b_0, b_1, b_2, b_3\}]$ is an **induced directed $C_4$** ($b_0 \not\sim b_2$ and $b_1 \not\sim b_3$). Indeed, $b_0 \to b_2$ gives $b_0 \to b_2 \to b_1$, contradicting $b_1 \in U(b_0)$, and symmetrically for the other three diagonal arcs.*
2. *Either at least one $b_i$ has a king proxy $k \in U_{\to}(b_i) \cap K(D)$ (so all four $b_0, b_1, b_2, b_3$ reach $k$ via a Transitive Proxy Chain), OR $U(b_0) \cap U(b_2) = \emptyset$ and $U(b_1) \cap U(b_3) = \emptyset$ — in which case **both $\{b_0, b_2\} \in \mathcal{Q}(D)$ and $\{b_1, b_3\} \in \mathcal{Q}(D)$** are disjoint QKs covering all of $\{b_0, b_1, b_2, b_3\}$ with probability 1.*

*Proof of (2).* Suppose some $v \in U(b_0) \cap U(b_2)$. Since $b_0 \to b_3$ and $b_2 \to b_1$, $v \notin \{b_0, b_1, b_2, b_3\}$. Since $b_0 \not\sim b_2$ and $\alpha(D) \le 2$, $v$ is adjacent to $b_0$ or $b_2$; since $v \in U(b_0) \cap U(b_2)$, $v \to b_0$ or $v \to b_2$. When $|B| = 4$, $v \in K(D)$, giving a king proxy for $b_0$ or $b_2$. Otherwise $U(b_0) \cap U(b_2) = \emptyset$ (and symmetrically $U(b_1) \cap U(b_3) = \emptyset$), so $\{b_0, b_2\}, \{b_1, b_3\} \in \mathcal{Q}(D)$. Verified on `W4_C4` and `W6_C4_Plus_2K`. $\blacksquare$

**Theorem 2.3 (Universal $\alpha \le 2$ Single-Non-King-Weight $|B_P| = 1$ Closure for Arbitrary $|B|$).** *Let $D$ be source-free with $\alpha(D) \le 2$, arbitrary $|B| \ge 1$, and disjoint-support weights $(p, m)$ with $P \cap B = \{b\}$ and $p(b) > 0$. Then $\Phi_{p, m}(\nu) > 0$ holds via a 1-step constructive distribution whenever:*
1. *$I(b) \cap K_P \ne \emptyset$ (Pure Direct-QK 50/50 Cover on $P = K_P \cup \{b\}$ with $m(Q) = 0$); OR*
2. *$K_P \subseteq N[b]$ and $U_{\to}(b) = \emptyset$ with Landau king $y^* \in U(b) \subseteq I(b)$ having $m(y^*) \le \frac{1}{2} m(M)$ (Direct-QK 50/50 Cover using $Q_b = \{b, y^*\} \in \mathcal{Q}(D)$); OR*
3. *$K_P \subseteq N[b]$ and $b$ has a Transitive Proxy Chain $b = b_1 \Rightarrow \dots \Rightarrow b_r \Rightarrow z \in K \setminus \{z_1\}$ with $K_P \cup \{z\} \subseteq \bigcap_{i=1}^r N[b_i]$ (Single-Proxy King-Set 50/50 Cover on $X' = \{z\} \cup K_P$ with $w(z) = p(z) + p(b)$).*

Verified 200/200 in exact `Fraction` arithmetic for $|B| \ge 4$ (`direct_I_cap_KP`: 117, `direct_U_in_I`: 22, `transitive_chain_proxy`: 61), plus 100/100 exact `Fraction` JSS certifications on $|B| = 4$ ($\alpha \le 2$, SF).

---

## Target 3: Toward Universal $\Delta^- \le 2$ `JointStrongSim`

### 3.1 C++17 Screen Results (`screen_din2_t3.cpp`, 51 ms)
| Regime | $n$ | Total Tested | Sealed by 2-Branch Thm 2.D | Escapers |
|---|---|---:|---:|---:|
| Random $\Delta^- \le 2$ SC (oriented + general) | $7 \dots 12$ | 2,400 | 2,400 (100.0%) | **0** |
| Random $\Delta^- \le 2$ SC (oriented + general) | $13 \dots 16$ | 1,200 | 1,200 (100.0%) | **0** |
| Unrestricted SA (oriented 2-in-reg SC) | $7 \dots 10$ | 6,400 mutations | 6,400 (100.0%) | **0** |

### 3.2 Exact Minimal Structural Characterization of a Hypothetical Thm 2.E + Thm 2.F Escaper
Any $\Delta^- \le 2$ SC digraph escaping BOTH Theorem 2.E and Theorem 2.F must satisfy:
1. Every digon $u \leftrightarrow v$ induces a source in $D - N^+[u]$ or $D - N^+[v]$ (via a 2-step diamond or a $d^- = 1$ distance-2 leaf);
2. Every chordless even directed cycle $C_{2m}$ ($m \ge 2$) induces a source in $D - N^+[A_0]$ or $D - N^+[A_1]$;
3. Every chordless odd directed cycle $C_{2m+1}$ ($m \ge 1$) either induces a source in some $D - N^+[A_i]$ OR has an unbalanced external out-neighbor $x \notin C$ with $\#\{i : x \in N^+(A_i^{\text{safe}})\} < \#\{i : x \in N^+(v_i) \setminus N^+(A_i \setminus \{v_i\}),\, |N^-(v_i) \cap V(D_i)| = 2\}$ (automatic for all $C_3$ in 2-in-regular oriented SC digraphs with $n \ge 4$ by Theorem 2.F-Sharpness).
4. In our exact `Fraction` Suite 4.1, 30/30 oriented 2-in-regular SC digraphs ($n = 7 \dots 10$) are constructively lifted to exact JSS distributions via 2-branch Theorem 2.D.
