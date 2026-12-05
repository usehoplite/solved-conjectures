# SQK Lane 172 Report: Independent Audit of Lane 169, Even-Order Oriented $\Delta^- \le 9$ Wall, and Odd Sink-Free $\Delta^- \le 7$ Frontier

**Target Conjecture (Small Quasi-Kernel, SQK):** Every finite loopless source-free digraph $D=(V,A)$ has an independent set $Q \subseteq V$ reaching every vertex in at most two outward arcs with $2|Q| \le |V|$.

**Working Scope:** `scratch/sqk-lane-audit-l169-even-d9-and-odd-d7/` (zero tracked repository or Lean files modified). All arithmetic claims are verified with exact integer and `fractions.Fraction` arithmetic in `verify_all.py` (3/3 suites PASS, exit code 0).

---

## Executive Summary

| Target | Outcome | Status |
|---|---|---|
| **Target 1: Audit of Lane 169 (`sc_320527cbb8dae0ad4e0a37dad212c6953eb18ce158cccf2a85e7ed52f615b0de`)** | **Theorem B (Even-order oriented $\Delta^- \le 8$, zero SF assumption) and Theorems C1–C4 are TRUE**, after repairing **two genuine poset-omission catches in Lemmas B4 and B5** (plus one minor arithmetic catch in Lemma B2 and a sharpening of Lemma B3 from $|S_u| \ge 7$ to $|S_u| \ge 8$). | **Repaired & Proved (100% airtight)** |
| **Target 2: Even-order oriented $\Delta^- \le 9 / 10$** | Derived the exact Sperner/Dilworth $(d,r)$ table for $d=1,2,3,4$. **No unconditional $\Delta^- \le 9$ sealing proof exists within single-step local discharging:** at optimal rates $r=(11/9, 10/9, 1, 2/3, 1/3)$, 6 residual sender states survive, and a closed 3-layer degree-balanced fractional charge model achieves net charge $+2b > 0$. Thus $\Delta^-_{\max} = 8$ is the sharp threshold of this local discharging method. | **Sharp Discharging Wall at $\Delta^- = 9$ (Theorem D Open)** |
| **Target 3: Odd-order oriented SF $\Delta^- \le 7$** | Cut Lane 169's 11 residual states to **10 unconditionally** (via $W_4 \cap V_0 \to 1/2$ plus forwarding from $W_2 \cap V_0(\alpha=4), W_3 \cap V_0(\alpha=4)$, with 0 positive receivers) and to **8** via the generalized $\alpha \ge 2$ $L_1^*$ Kill Shot on $V_1, d^+=1$. Full closure (Theorem E) remains **open**; a 3-layer fractional degree-balanced charge model has net charge $+39b/5 > 0$, and bounded C++17 SA (`timeout 30s`, `22,451,095` evaluations) found **0** witnesses (best deficit score `84` at $n=19$). | **11 $\to$ 10 $\to$ 8 Cut (Theorem E Open)** |

---

## 1. Independent Mathematical Audit of Lane 169 (`sc_320527cbb8dae0ad4e0a37dad212c6953eb18ce158cccf2a85e7ed52f615b0de`)

Let $D=(V,A)$ be a hereditary minimal counterexample (min-CE) to SQK of order $n = |V|$, with parity offset $e = 1$ if $n$ is even and $e = 0$ if $n$ is odd. For any $u \in V$, let $W = N^+(u)$ ($d = d^+(u) = |W|$), $S_u = \{s \in V \setminus (\{u\} \cup W) : N^-(s) \subseteq W\}$, and $\alpha(v) = |\bigcap_{x \in N^-(v)} N^-(x)|$. Then $\sum_{u \in V} |S_u| = \sum_{v \in V} \alpha(v)$ and $\sum_{u \in V} d^+(u) = \sum_{v \in V} d^-(v)$.

Recall the **$S_u$-first greedy peeling (Theorem 2.1+):** delete $N^+[u] = \{u\} \cup W$ to form $H^{(0)}$, greedily peel $Q_1 \subseteq S_u$ together with $R_1 = N^+(Q_1) \cap V(H^{(0)})$, continue greedy peeling $(Q_2, R_2)$ on the remainder, and separate isolated sources $S_{\text{iso}} = I_{\text{cov}} \sqcup S_{\text{rem}}$ from the source-free core $H'$. Every min-CE satisfies:
- **Theorem 2.1+:** $|S_{\text{rem}}| \ge d + 2 + e + (|R_0| - |Q_0|) + |I_{\text{cov}}|$, hence $|S_u| = |S_{\text{rem}}| + |Q_1| \ge d + 2 + e + |R_1|$ (where $r := |R_1|$).
- **1-Seed Hit-Capability:** $N^-(u) \cap (Q_0 \cup V(H')) \neq \emptyset$ (otherwise lifting any QK $Q'$ of $H'$ to $Q' \cup Q_0 \cup \{u\}$ yields an independent QK of $D$ of size $\le \lfloor n/2 \rfloor$).
- **Even-$n$ Zero-Sink (Lane 166):** Every even-order hereditary SQK min-CE (arbitrary digons) has $Z(D) = \emptyset$.

### 1.1 Audit of Lemmas B1–B5 (Catches & Complete Repairs)

#### Lemma B1 (Universal Even-$n$ Dominated-Twin Exclusion) — **100% AIRTIGHT**
**Statement:** In any even-order hereditary SQK min-CE $D$ (arbitrary digons and sinks), no distinct vertices $s_1 \neq s_2$ satisfy $N^-(s_1) \supseteq N^-(s_2)$ and $N^+(s_1) \subseteq N^+(s_2)$.

**Proof:** Since $D$ is loopless, $s_2 \notin N^+(s_2) \supseteq N^+(s_1)$, so $s_1 \not\to s_2$. Let $H = D - \{s_1\}$. Any $v \in V(H)$ with $s_1 \in N^-(v)$ has $v \in N^+(s_1) \subseteq N^+(s_2)$, so $s_2 \in N^-_H(v)$; hence $H$ is source-free of odd order $n-1$ and has a QK $Q_H$ with $|Q_H| \le \frac{n}{2} - 1$.
- If $Q_H$ 2-reaches $s_1$ in $D$, then $Q_H$ is a QK of $D$ of size $\le \frac{n}{2} - 1 < \frac{n}{2}$, contradiction.
- Otherwise, $Q_H$ does not 2-reach $s_1$. Since $N^-(s_2) \subseteq N^-(s_1)$, no vertex of $Q_H$ can 1-reach or 2-reach $s_2$ in $H$ (else it would 1- or 2-reach $s_1$ in $D$). Because $Q_H$ is a QK of $H$, we must have $s_2 \in Q_H$. Moreover, $s_2 \not\to s_1$ (else $Q_H$ 1-reaches $s_1$), no $q \in Q_H$ has $q \to s_1$, and no $q \in Q_H$ has $s_1 \to q$ (else $s_2 \to q$, contradicting independence of $Q_H$). Thus $Q_H \cup \{s_1\}$ is an independent QK of $D$ of size $\le \frac{n}{2}$, contradiction. $\square$

*Verification:* `150/150` constructive lifts verified in `verify_all.py` (including digons, sinks, and $s_2 \to s_1$ arcs).

---

#### Poset Formulation for Even-$n$ Oriented Min-CEs
For any $u \in V(D)$ in an even-order oriented min-CE with $W = N^+(u)$ ($|W|=d$) and $R_1$ ($|R_1|=r$), every $s \in S_u = Q_1 \sqcup S_{\text{rem}}$ has:
- $A(s) := N^-(s)$ a nonempty subset of $W$;
- $B(s) := N^+(s)$ a nonempty subset of $(\{u\} \cup W \cup R_1) \setminus A(s)$ (nonempty since $Z(D) = \emptyset$; disjoint from $A(s)$ since $D$ is oriented).

By Lemma B1, $\{(A(s), B(s)) : s \in S_u\}$ is an antichain of size $|S_u| \ge d + 3 + r$ in the poset
$$\mathcal{P}(d, r) := \big\{(A, B) : \emptyset \neq A \subseteq W,\ \emptyset \neq B \subseteq (\{u\} \cup W \cup R_1) \setminus A\big\},$$
ordered by $(A_1, B_1) \preceq (A_2, B_2) \iff A_1 \supseteq A_2 \text{ and } B_1 \subseteq B_2$.

#### Lemma B2 (Even-$n$ $V_0 \implies d^+ \ge 3$) — **TRUE (Minor Arithmetic Catch)**
- For $u \in V_0$, $r = 0$ and $|S_u| \ge d + 3$.
- $d = 1, r = 0$: $|\mathcal{P}(1, 0)| = 1$, $\max\text{AC} = 1 < 4$. Impossible.
- $d = 2, r = 0$: $|\mathcal{P}(2, 0)| = 7$, exact Dilworth $\max\text{AC} = 4 < 5$. Impossible.
- **Minor Catch on Lane 169:** Lane 169 stated `3 < 5` for $d=2, r=0$; the exact max antichain of $\mathcal{P}(2, 0)$ is `4` ($\{(\{w_1\},\{u\}), (\{w_1\},\{w_2\}), (\{w_2\},\{u\}), (\{w_2\},\{w_1\})\}$). Since $4 < 5$, Lemma B2 remains 100% true. $\square$

#### Lemma B3 (Even-$n$ $d^+ = 1$) — **TRUE & SHARPENED ($|S_u| \ge 8, \Delta_\beta \ge 3$)**
- For $d = 1$ ($W = \{w\}$), every $s \in S_u$ has $A(s) = \{w\}$, so $\{B(s) : s \in S_u\}$ is a Sperner family on $\{u\} \cup R_1$ (size $r+1$).
- Thus $|S_u| \le \binom{r+1}{\lfloor(r+1)/2\rfloor}$ while $S_u$-first peeling requires $|S_u| \ge 4 + r$.
- Checking $r = 0, 1, 2, 3$: $\binom{1}{0} = 1 < 4$, $\binom{2}{1} = 2 < 5$, $\binom{3}{1} = 3 < 6$, **and $\binom{4}{2} = 6 < 7$!** (Lane 169 stopped at $r \ge 3$ giving $|S_u| \ge 7, \Delta_\beta \ge 2$.)
- Therefore **$r \ge 4$** and **$|S_u| \ge 4 + 4 = 8$**, giving **$\Delta_\beta(u) \ge 3$** (since $u \in V_1$ has $\beta = 4$ and $|S_u| - d^+(u) \ge 7 = 4 + 3$).
- **Sharpened Corollary B3:** If $d^+(s) = 1$ with $N^+(s) = \{x\}$, then $S_s \subseteq N^+(x)$, so $d^+(x) \ge |S_s| \ge 8$. Thus **no $d^+ = 1$ vertex points to any $d^+ \le 7$ vertex**. In particular, whenever $d^+(u) \le 7$, $B(s) = \{u\}$ is strictly forbidden in $\mathcal{P}(d, r)$. $\square$

#### Lemma B4 (Even-$n$ $d^+ = 2$) — **GENUINE CATCH IN LANE 169; REPAIRED FOR ALL $d^-(u) \le 4$**
- **Catch on Lane 169:** For $d = 2, r = 1$ ($R_1 = \{r_1\}$) with $B \neq \{u\}$ (by Cor B3), Lane 169 analyzed a 10-element poset with $\max\text{AC} = 4 < 5$. However, the full poset $\mathcal{P}_{\neq\{u\}}(2, 1)$ has **14 elements** and a **unique size-6 antichain** $\mathcal{A}_6$, which has `4` members containing $u \in B$. Thus Lane 169's stated unrestricted claim ("all $d^+(u) = 2$ have $|S_u| \ge 7$") is **not proved** by poset size alone when $d^-(u) \ge 5$.
- **Exact Repair (Proved for all $d^-(u) \le 4$):**
  - If $r \ge 2$, then $|S_u| \ge 2 + 3 + 2 = 7$ ($\Delta_\beta \ge 1$) automatically.
  - If $r = 1$ and $|S_u| = 6$, the realization must be the unique size-6 antichain $\mathcal{A}_6$ of $\mathcal{P}_{\neq\{u\}}(2,1)$, which contains 4 elements with $u \in B$.
  - Since every $s \in S_u$ with $u \in B(s)$ lies in $N^-(u)$, we need $d^-(u) \ge 4$; hence **$d^-(u) \le 3$ is immediately impossible** (`0` size-6 antichains with `max_u <= 3`).
  - For **$d^-(u) = 4$**, all 4 in-neighbors of $u$ lie in $S_u$. Crucially, $\mathcal{A}_6$ contains the element $q^* = (\{w_1\}, \{r_1, w_2\})$ with $r_1 \in B(q^*)$ and $u \notin B(q^*)$. In $S_u$-first greedy peeling, we are free to select $Q_1 = \{q^*\}$, deleting $R_1 = \{r_1\}$. Every remaining vertex $s \in S_u \setminus \{q^*\}$ then has $N^+(s) \subseteq \{u, w_1, w_2, r_1\}$, so all 5 vertices of $S_u \setminus \{q^*\}$ — including **all 4 in-neighbors of $u$** — land in $S_{\text{rem}}$, disjoint from $Q_0 \cup V(H')$. This violates 1-Seed Hit-Capability ($N^-(u) \cap (Q_0 \cup V(H')) \neq \emptyset$). Contradiction!
  - Therefore, every $u$ with $d^+(u) = 2$ and $d^-(u) \le 4$ satisfies $|S_u| \ge 7$ ($\Delta_\beta(u) \ge 1$). (On $\Delta^- \le 8$, every $V_1$ sender has $d^-(u) \le 3$, so this suffices completely for Theorem B, and $d^-(u) \le 4$ even covers $\Delta^- = 9$.) $\square$

#### Lemma B5 (Even-$n$ $W_1 \cap V_0$ at $d^+ = 3$) — **GENUINE CATCH IN LANE 169; REPAIRED VIA HIT-CAP + $\alpha(w_j) = 0$**
- **Catch on Lane 169:** For $d = 3, r = 0$ ($W = \{w_1, w_2, w_3\}$) with $B \neq \{u\}$ (by Cor B3), Lane 169 claimed a 14-element poset with a unique size-6 antichain forcing $d^-(u) \ge 2$. In reality, the full poset $\mathcal{P}_{\neq\{u\}}(3, 0)$ has **24 elements**, and restricting only to `max_u <= 1` leaves **49 size-6 antichains**!
- **Exact Repair (for Theorem B on $\Delta^- \le 8$):**
  1. Since $u \in W_1 \cap V_0$, we have $Q_0(u) = \emptyset$ and $d^-(u) = 1$. By 1-Seed Hit-Capability, the unique in-neighbor of $u$ lies in $V(H')$, disjoint from $S_u$. Hence **`max_u == 0`** (no $s \in S_u$ points to $u$).
  2. In $\mathcal{P}_{u \notin B}(3, 0)$, exact enumeration proves there is a **UNIQUE** size-6 antichain:
     $$\mathcal{A}_6^* = \big\{(\{w_i\}, \{w_j\}) : 1 \le i \neq j \le 3\big\}.$$
  3. Thus for every $j \in \{1, 2, 3\}$, the vertex $w_j \in N^+(u)$ has two distinct in-neighbors $s_a, s_b \in S_u$ with $N^-(s_a) = \{w_k\}$, $N^-(s_b) = \{w_\ell\}$ ($k \neq \ell$), and $d^+(s_a) = d^+(s_b) = 1$.
  4. Therefore:
     - $\alpha(w_j) = \big|\bigcap_{x \in N^-(w_j)} N^-(x)\big| \le |N^-(s_a) \cap N^-(s_b)| = |\{w_k\} \cap \{w_\ell\}| = 0$;
     - $d^-(w_j) \ge 3$ (since $u, s_a, s_b \in N^-(w_j)$);
     - By Sharpened Lemma B3, $s_a, s_b$ have $d^+ = 1 \implies \Delta_\beta \ge 3$, so on $\Delta^- \le 8$, $c_0^*(s_a) = \alpha(s_a) - 1 - 4 - \Delta_\beta(s_a) \le 8 - 8 = 0$ (both $s_a, s_b$ are **non-senders**!).
  5. Consequently, even if $u \in W_1 \cap V_0$ at $d^+(u) = 3$ is NOT forbidden outright, having $u$ send $+4/3$ along each of its 3 out-arcs $u \to w_1, w_2, w_3$ yields $c_1^*(u) \le (8 - 1 - 3) - 3 \cdot \frac{4}{3} = 0$, while each $w_j$ receives charge from at most $d^-(w_j) - 2$ in-neighbors, giving
     $$c_1^*(w_j) \le (0 - d^-(w_j) - 3) + (d^-(w_j) - 2) \cdot \frac{4}{3} = \frac{d^-(w_j) - 17}{3} \le \frac{8 - 17}{3} = -3 < 0.$$
     (Note also that $u \in W_1 \cap V_0$ with $c_0(u) > 0$ has $\alpha(u) \ge 5$, so its unique in-neighbor has $d^- \ge 5$ and sends $0$ on $\Delta^- \le 8$.) $\square$

---

### 1.2 Repaired Theorem B (100% Even-Order Oriented $\Delta^- \le 8$, Zero SF Assumption) — **PROVED**

**Theorem B (Repaired):** Every even-order oriented hereditary SQK min-CE satisfies $\Delta^-(D) \ge 9$, $\Delta^+(D) \ge 6$, and $Z(D) = \emptyset$.

**Discharging Rules (Single-Step, Exact `Fraction`):**
Define $c_0^*(v) = \alpha(v) - d^-(v) - \beta(v) - \Delta_\beta(v)$, where $\beta(v) = 3$ ($V_0$) or $4$ ($V_1$), and $\Delta_\beta(v) = 3$ if $d^+(v)=1$, $1$ if $d^+(v)=2 \land d^-(v) \le 4$, and $0$ otherwise.
1. Every sender ($c_0^*(v) > 0$) in $W_1, W_2, W_3$ (except $W_1 \cap V_0$ at $d^+=3$) sends $+1$ per out-arc.
2. Every sender in $W_1 \cap V_0$ at $d^+=3$ sends $+4/3$ per out-arc.
3. Every sender in $W_4 \cap V_0$ ($\alpha=8, c_0=1$) sends $+1/2$ per out-arc.
4. Every vertex in $W_1 \cap V_0$ at $\alpha=4$ ($c_0=0$, receiving $\le 1/2$ from $W_4$) forwards $+1/2$ per out-arc.

**Verification & Strict-Negative Witness (`verify_all.py` Suite 1):**
- Across all `994` `(d^-, alpha, V0/V1, d^+)` states, `0` positive sender states and `0` positive receiver states survive ($c_1^*(v) \le 0$ for all $v \in V$).
- **Strict-negative witness ($c_1^* \equiv 0$ is impossible):**
  1. Every active receiver of $W_1$ or $W_2$ has $c_1^* \le -1 < 0$ (and special $w_j$ receivers of $W_1 \cap V_0, d^+=3$ have $c_1^* \le -3 < 0$).
  2. Every sender in $W_3$ has $c_1^* \le -1 < 0$ and every sender in $W_4$ has $c_1^* \le -1/2 < 0$.
  3. Thus $c_1^* \equiv 0$ forces **zero senders** in $D$, so $c_0^*(v) = 0$ everywhere, forcing $\alpha(v) \ge d^-(v) + 3$ for all $v \in V$. Taking $v$ with $d^-(v) = \Delta^-(D)$ gives $\Delta^-(D) + 3 \le \alpha(v) \le \Delta^-(D)$, contradiction! $\square$

---

### 1.3 Audit of Theorems C1–C4 — **100% AIRTIGHT**

- **Theorem C1 (Zero-Multi-Layer-Sinks):** If $v \in V(D_0)$ has $S = N^+_D(v) \subseteq Z$ ($|S| \ge 1$), then $H = D - (\{v\} \cup S)$ is source-free of order $n - 1 - |S|$. Lifting a QK $Q_H$ of $H$ gives either $Q_H$ (if $Q_H$ 1-reaches $v$, hence 2-reaches $S$) or $Q_H \cup \{v\}$ (independent since $N^+(v) = S \notin V(H)$), with $2|Q| \le n + 1 - |S| \le n$, contradiction. Verified `100/100` lifts in `verify_all.py`.
- **Theorem C2 (Sink-Bearing Zero-Sum Identity & Oriented $\Delta^- \le 4$):** $\sum_{v \in D_0}(\alpha(v) - d^-(v) - \beta(v)) + \sum_{z \in Z}(\alpha_Z(z) - d^-(z)) \ge 0$. When $\alpha_Z(z) \le d^-(z)$ for all $z \in Z$ and $\Delta^- \le 4$, the unique positive state in $D_0$ is $W_1 \cap V_0$ at $\alpha=4$ ($c_0 = +1$), which has $\ge 1$ out-neighbor $w \in D_0$ (by C1). Sending $+1$ to $D_0$-out-neighbors gives $c_1(w) \le (1 - d^-(w) - 2) + d^-(w) = -1 < 0$; zero senders forces $\alpha(v) \ge d^-(v)+2$ on $D_0$, contradiction. On $\Delta^- \le 2$, every $v \in D_0$ has $c_0(v) \le -1$, forcing $|Z \cap W_1| \ge |V(D_0)|$. Verified in `verify_all.py`.
- **Theorem C3 (StrongSim Sink-Elimination & LQK/WLQK Equivalence):** For $D_{\text{sink}}(D_0, L)$, any QK $Q$ of $D_0$ lifts to $\widehat{Q}$ of size $|Q| + L(|V(D_0)| - |N^+[Q]|)$. Explicit disjoint 2-QK $N^+$-covers:
  - $C_{11}(1,2,4)$: $Q_1 = \{0,5\}, Q_2 = \{1,6\}$ ($|Q_i|=2$, $|N^+[Q_i]| = 8$, $8+8=16 \ge 11$).
  - $F_{21}$ (Cayley digraph of $\mathbb{Z}_3 \ltimes \mathbb{Z}_7$ with generators $\{y, yx\}$): $|Q_1|=|Q_2|=6$ disjoint, $|N^+[Q_1]| = |N^+[Q_2]| = 15$ ($15+15=30 \ge 21$).
  Both kill $D_{\text{sink}}(D_0, L)$ for **all $L \ge 1$**. In the large-weight limit ($L \to \infty$ / $\sum w \to \infty$), excluding uniform private sinks is equivalent to Unweighted LQK $\ge 1/2$, and arbitrary private-sink multiplicities to Plain WLQK $\ge 1/2$.
- **Theorem C4 (Near-Full 1-Private-Sink Closure):** On odd-order $D = D_0 \sqcup Z_{\text{priv}}$ with $z_{\text{priv}}(v) \le 1$, since $D_0$ is sink-free (C1), any QK $Q_0$ of $D_0$ satisfies $|N^+_{D_0}[Q_0]| \ge |Q_0| + 1$. Lifting $Q_0$ adds at most $|V(D_0)| - |N^+_{D_0}[Q_0]| \le |V(D_0)| - |Q_0| - 1$ sinks, so $|Q| \le |V(D_0)| - 1$. For $D$ to be an odd min-CE, $2(|V(D_0)| - 1) \ge |V(D_0)| + |Z| + 1 \iff |Z| \le |V(D_0)| - 3$. Verified `100/100` random instances in `verify_all.py`.

---

## 2. Even-Order Oriented Sperner/Dilworth Table & Sharp $\Delta^- = 9$ Wall

### 2.1 Exact Sperner/Dilworth $(d, r)$ Table ($B \neq \{u\}$ by Cor B3)

| $d = d^+(u)$ | $r = |R_1|$ | $|\mathcal{P}_{\neq\{u\}}(d, r)|$ | Exact Dilworth $\max\text{AC}$ | Required $|S_u| \ge d + 3 + r$ | Feasible? |
|---:|---:|---:|---:|---:|:---:|
| 1 | 0 | 0 | 0 | 4 | **NO** |
| 1 | 1 | 2 | 1 | 5 | **NO** |
| 1 | 2 | 6 | 3 | 6 | **NO** |
| 1 | 3 | 14 | 6 | 7 | **NO** |
| 1 | 4 | 30 | 10 | 8 | YES ($\Delta_\beta \ge 3$) |
| 2 | 0 | 4 | 2 | 5 | **NO** |
| 2 | 1 | 14 | 6 | 6 | Only if $d^-(u) \ge 5$ (Repaired B4) |
| 2 | 2 | 34 | 13 | 7 | YES ($\Delta_\beta \ge 1$ for $d^- \le 4$) |
| 3 | 0 | 24 | 9 | 6 | Unique AC at `max_u=0` (Repaired B5) |
| 3 | 1 | 62 | 21 | 7 | YES ($\Delta_\beta = 0$) |
| 4 | 0 | 100 | 30 | 7 | YES ($\Delta_\beta = 0$) |

### 2.2 Why Even-Order Oriented $\Delta^- \le 9$ Hits a Genuine Single-Step Discharging Wall

For a general $\Delta^- = D$, the maximum safe sending rate from $W_1$ without creating a positive $W_D \cap V_0(\alpha=1)$ receiver is $r_1 \le 1 + \frac{2}{D}$ (since $c_0(w) = 1 - D - 3 = -D - 2$, so $D \cdot r_1 \le D + 2$). Comparing $r_1 = 1 + \frac{2}{D}$ against the demand of $W_1 \cap V_1$ ($d^+=3$, $c_0 = D - 5$) and $W_1 \cap V_0$ ($d^+=4$, $c_0 = D - 4$):
- $W_1 \cap V_1$ ($d^+=3$): $\frac{D - 5}{3} \le 1 + \frac{2}{D} \iff D^2 - 8D - 6 \le 0$ (holds at $D = 8$: $-6 < 0$; **fails at $D = 9$: $+3 > 0$**).
- $W_1 \cap V_0$ ($d^+=4$): $\frac{D - 4}{4} \le 1 + \frac{2}{D} \iff D^2 - 8D - 8 \le 0$ (holds at $D = 8$: $-8 < 0$; **fails at $D = 9$: $+1 > 0$**).

At $D = 9$ with optimal receiver-safe rates $r = (11/9, 10/9, 1, 2/3, 1/3)$, **6 residual sender states** survive:

| $d^-$ | $\alpha$ | Type | $d^+$ | $c_0$ | $\Delta_\beta$ | $c_0^*$ | $c_1^*$ |
|---:|---:|:---:|---:|---:|---:|---:|---:|
| 1 | 8 | $V_0$ | 3 | 4 | 0 | 4 | $+1/3$ |
| 1 | 9 | $V_0$ | 3 | 5 | 0 | 5 | $+4/3$ |
| 1 | 9 | $V_0$ | 4 | 5 | 0 | 5 | $+1/9$ |
| 1 | 9 | $V_1$ | 2 | 4 | 1 | 3 | $+5/9$ |
| 1 | 9 | $V_1$ | 3 | 4 | 0 | 4 | $+1/3$ |
| 2 | 9 | $V_0$ | 3 | 4 | 0 | 4 | $+2/3$ |

**Closed 3-Layer Fractional Positive-Charge Obstruction at $\Delta^- = 9$:**
Consider a 3-layer fractional degree-balanced charge model (NOT a realized digraph counterexample, but a proof that no purely local charge redistribution over `(d^-, d^+, alpha, V0/V1)` states can seal $\Delta^- = 9$):
- Layer $A$ (weight $9b$): $d^-=1, d^+=2, \alpha=9, V_1, \Delta_\beta=1 \implies c_0^* = +3$.
- Layer $B$ (weight $1b$): $d^-=9, d^+=9, \alpha=9, V_0, \Delta_\beta=0 \implies c_0^* = -3$.
- Layer $C$ (weight $2b$): $d^-=9, d^+=9/2, \alpha=1, V_0, \Delta_\beta=0 \implies c_0^* = -11$.
Total in-degree = total out-degree = $36b$, and total charge is $9b(3) + 1b(-3) + 2b(-11) = +2b > 0$. Thus **$\Delta^-_{\max} = 8$ is sharp** for local discharging with Lemmas B1–B5; sealing $\Delta^- = 9$ (proposed Theorem D) requires new non-local structural constraints.

---

## 3. Odd-Order Oriented Sink-Free $\Delta^- \le 7$ Frontier

### 3.1 Residual State Reduction: $11 \to 10$ (Unconditional) $\to 8$ (Generalized $L_1^*$)

Starting from Lane 169's 11 grouped residual sender states on odd-order oriented sink-free $\Delta^- \le 7$:
1. **Unconditional cut ($11 \to 10$):** Have $W_4 \cap V_0$ ($\alpha=7$, $c_0 = +1$, $d^+ \ge 2$) send $+1/2$ per out-arc, and forward $+1/2$ per out-arc from $W_1 \cap V_0(\alpha=3)$, $W_2 \cap V_0(\alpha=4)$, and $W_3 \cap V_0(\alpha=4)$ (all have $d^+ \ge 2$). Exact `Fraction` verification (`verify_all.py` Suite 3) confirms **0 positive receivers** (`max_recv_c1 = 0`) and kills the entire $W_4 \cap V_0(\alpha=7)$ parametric family.
2. **Generalized $L_1^*$ cut ($10 \to 8$):** Lane 164's 7-Step $L_1^*$ Kill Shot only requires that no $s \in S_u$ points to $u$ (which follows from $\alpha(u) \ge 2$ for **all** $d^-(u)$, since $s \in S_u \implies d^-(s)=1$). Applying $\Delta_\beta(u) \ge 1$ to $(2, 7, V_1, 1)$ and $(3, 7, V_1, 1)$ cuts the residual list from 10 to **8**:

| # | $d^-$ | $\alpha$ | Type | $d^+$ | $c_0$ | $c_1^*$ | Status |
|---:|---:|---:|:---:|---:|---:|---:|:---|
| 1 | 1 | 6 | $V_0$ | 2 | 3 | $+1$ | Open |
| 2 | 1 | 7 | $V_0$ | 2 | 4 | $+2$ | Open |
| 3 | 1 | 7 | $V_0$ | 3 | 4 | $+1$ | Open |
| 4 | 1 | 7 | $V_1$ | 1 | 3 | $+1$ | Open (after $\Delta_\beta=1$) |
| 5 | 1 | 7 | $V_1$ | 2 | 3 | $+1$ | Open |
| 6 | 2 | 7 | $V_0$ | 2 | 3 | $+1$ | Open |
| 7 | 2 | 7 | $V_1$ | 1 | 2 | $+1$ | Killed by generalized $L_1^*$ ($\Delta_\beta=1$) |
| 8 | 3 | 7 | $V_0$ | 2 | 2 | $+1$ | Open |
| 9 | 3 | 7 | $V_0$ | 3 | 2 | $+1/2$ | Open |
| 10 | 3 | 7 | $V_1$ | 1 | 1 | $+1/2$ | Killed by generalized $L_1^*$ ($\Delta_\beta=1$) |

### 3.2 Fractional Wall & Bounded C++17 SA Search

- **Closed 3-Layer Fractional Positive-Charge Obstruction at Odd SF $\Delta^- = 7$:**
  - Layer $A$ ($7b$): $d^-=1, d^+=2, \alpha=7, V_1 \implies c_0 = +3$.
  - Layer $B$ ($1b$): $d^-=7, d^+=7, \alpha=7, V_0 \implies c_0 = -2$.
  - Layer $C$ ($\frac{7}{5}b$): $d^-=7, d^+=2, \alpha=1, V_0 \implies c_0 = -8$.
  Total in-degree = total out-degree = $\frac{119}{5}b$, net charge = $+\frac{39}{5}b > 0$. This explains why single-step local discharging cannot close the remaining 8 states (Theorem E remains open).
- **Bounded C++17 Simulated Annealing (`sa_odd_sf_d7_l172.cpp`):**
  Compiled with `g++ -O3 -std=c++17` and run under `timeout 30s`, searching for an odd-order oriented sink-free $\Delta^- \le 7$ digraph simultaneously passing Theorem 2.1+, 1-Seed Hit-Capability, $(S_{\text{iso}} \cup I_{\text{cov}})$ Clean-Domination, and $Q_0$-Domination.
  - Result: **`22,451,095` evaluations**, **0 score-0 witnesses** (best deficit score `84` at $n = 19$). Note: a bounded heuristic search finding no zero-score witness is empirical evidence only, not a proof of non-realizability.

---

## 4. Reproducibility

```bash
python3 scratch/sqk-lane-audit-l169-even-d9-and-odd-d7/verify_all.py
# Exit code 0:
# [PASS] Suite 1 (Lane 169 Audit + Repairs)
# [PASS] Suite 2 (Even-n Sperner/Dilworth & Delta^-=9 Wall)
# [PASS] Suite 3 (Odd SF Delta^-<=7)

g++ -O3 -std=c++17 scratch/sqk-lane-audit-l169-even-d9-and-odd-d7/sa_odd_sf_d7_l172.cpp -o /tmp/sa_l172 && timeout 30s /tmp/sa_l172
```
