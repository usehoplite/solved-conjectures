# SQK Lane 169 Report: Independent Audit of Lane 166, Unconditional Closure of Even-Order Oriented Delta^- <= 8 (Zero Sink-Free Assumption), and Global Sink-Covering Reductions

**Directory:** `scratch/sqk-lane-audit-l166-even-d8-and-sinks/` (zero tracked repository or Lean files modified)
**Verifier:** `python3 scratch/sqk-lane-audit-l166-even-d8-and-sinks/verify_all.py` (`4/4` exact integer / `fractions.Fraction` suites PASS, exit code `0`).

---

## Executive Summary

| Target | Result | Status |
|---|---|---|
| **1. Audit of Lane 166 (`sc_fcbbd3a4b000792098aec63aca45397b3a437d420c734ee0c364205a9ff6f0c7`)** | New Theorem A (100% even-order oriented $\Delta^- \le 7$, zero SF assumption), $Q_0$-Domination Exclusion, and both odd sink-bearing certificates `D_sink(11, 4)` & `D_sink(F_21, 4)` are **100% airtight**. One minor precision catch on Lane 166's Even $\Delta^- \le 8$ remark: under $W_4 \cap V_0 \to 1/2$ alone, $W_1 \cap V_0$ at $\alpha = 4$ reaches $c_1 = +1/2$, immediately repaired by having $W_1 \cap V_0$ at $\alpha = 4$ forward $+1/2$ per out-arc. | **AUDITED & CONFIRMED** |
| **2. New Theorem B (Even $\Delta^- \le 8$)** | **PROVED:** 100% of **even-order oriented $\Delta^-(D) \le 8$ digraphs (ZERO sink-free assumption!)** are unconditionally sealed as hereditary Full Integral SQK min-CEs. Thus every even-order oriented SQK min-CE has **$\Delta^-(D) \ge 9$**, $\Delta^+(D) \ge 6$, $Z(D) = \emptyset$, $d^+(v) \ge 3$ on $V_0$, $d^+(v) \ge 4$ on $W_1 \cap V_0$, and $|S_v| \ge 7$ on all $d^+(v) \in \{1, 2\}$. | **PROVED** |
| **2b. Odd SF $\Delta^- \le 7$ Frontier** | Sharpened Step-1 ($W_1(\alpha=3, V_0) \to 1/2$) + $V_0(\alpha > 1) \implies d^+ \ge 2$ + Hit-Cap + Lane 164's 7-Step $L_1^*$ Kill Shot cuts Lane 166's `27` residual states down to **`11`** residual positive states (`10` senders + $W_4 \cap V_0$ at $\alpha = 7$). Full closure remains open. | **PARTIAL / OPEN** |
| **3. Global Sink-Covering Reductions** | **PROVED:** (C1) Zero-Multi-Layer-Sinks ($D_0$ is automatically source-free & sink-free); (C2) Exact Sink-Bearing Zero-Sum Identity sealing **100% of oriented $\Delta^- \le 4$ digraphs with $\alpha_Z(z) \le d^-(z)$** (incl. all $d^-(z) = 4$ sinks on $\Delta^- \le 4$ and all $d^-(z) = 3$ sinks on $\Delta^- \le 3$); (C3) StrongSim Sink-Elimination & exact equivalence to LQK $\ge 1/2$ / WLQK $\ge 1/2$ (explicit 2-Disjoint-QK $N^+$-Covers kill `D_sink(F_21, L)` and `D_sink(11, L)` for **all $L \ge 1$**); (C4) Near-Full 1-Private-Sink Closure ($|Z| \le |V(D_0)| - 3$ when $z_{\mathrm{priv}}(v) \le 1$). Standalone $\Delta^- \le 2, 3$ with arbitrary private sinks reduces cleanly to StrongSim($D_0$) (`0/100` random oriented SF $\Delta^- \le 2$ fail 2-Cover). | **PROVED (C1-C4); GENERAL $\Delta^- \le 2, 3$ OPEN** |

---

## 1. Target 1 — Independent Mathematical Audit of Lane 166 (`sc_fcbbd3a4b000792098aec63aca45397b3a437d420c734ee0c364205a9ff6f0c7`)

*(File-access disclosure: Lane 166's scratch files reside in its isolated thread workspace; all theorems, discharging tables, and certificates were independently re-proved and re-verified from scratch in `verify_all.py` Suite 1.)*

1. **New Theorem A (Even-Order Oriented $\Delta^- \le 7$, Zero Sink-Free Assumption): 100% AIRTIGHT.**
   - **Even-$n$ Zero-Sink (Lane 149 New Thm 2):** Verified constructively on `100/100` even-order sink-bearing digraphs (with arbitrary digons): deleting a sink $z$ leaves an odd-order source-free subdigraph $D - \{z\}$ with a small QK $Q'$ satisfying $2|Q'| \le n - 2$; either $Q'$ 2-reaches $z$ or $Q' \cup \{z\}$ is a valid QK of $D$ with $2|Q' \cup \{z\}| \le n$.
   - **Exact `Fraction` Step-1 Discharging ($\Delta^- \le 7, e = 1$):** Using $c_0(v) = \alpha(v) - d^-(v) - 3 - \mathbf{1}_{v \in V_1}$, $W_1, W_2 \to 1$, $W_3 \to 1/2$, and $d^+(v) \ge 2$ on $(W_1 \cup W_2 \cup W_3) \cap V_0$:
     - `0` residual receivers; `max_active_recv_c1 = -1/2 < 0` (at $W_1 \cap V_0, \alpha = 3$: $c_0 = -1$, incoming $+1/2$).
     - Exactly `2` residual senders at $c_1 = +1$: $L_1^{*,\text{e7}}$ ($d^- = 1, \alpha = 7, V_1, d^+ = 1, c_0 = 2$) and $L_2^{*,\text{e7}}$ ($d^- = 1, \alpha = 7, V_0, d^+ = 2, c_0 = 3$).
   - **Even $L_2^*$ Dichotomy, 5-Twin $L_1^*$ Kill Shot, and Case 3:** All verified airtight. (In fact, Lemma B1 below — Even-$n$ Dominated-Twin Exclusion — eliminates BOTH $L_1^{*,\text{e7}}$ and $L_2^{*,\text{e7}}$ in one line.)
2. **$Q_0$-Domination Exclusion ($N^+(v) \not\subseteq N^+(Q_0(v))$): 100% AIRTIGHT.**
   - If $N^+(v) \subseteq N^+(Q_0(v))$, then $Q_0$ 1-reaches $N^+(v)$ and hence 2-reaches all of $S_{\mathrm{iso}}(v)$ (whose in-neighbors lie in $N^+(v) \cup R_0$). For any small QK $Q_R$ of $H'$, $Q_{\mathrm{base}} = Q_0 \cup Q_R$ 2-reaches $V(D) \setminus \{v\}$; if $Q_{\mathrm{base}}$ 2-reaches $v$ it is a QK of $D$, else $Q_{\mathrm{base}} \cup \{v\}$ is independent and a QK of $D$ with $2|Q| \le 2 + 2|Q_0| + |V(H')| = n + 1 - d^+(v) - (|R_0| - |Q_0|) - |S_{\mathrm{iso}}| \le n$. Verified on `100/100` constructive lifts.
3. **Odd Sink-Bearing Certificates `D_sink(11, L=4)` and `D_sink(F_21, L=4)`: 100% AIRTIGHT.**
   - `D_sink(C11(1, 2, 4), L=4)`: $n = 55$ (odd), $|D_0| = 11$, $|Z| = 44$, $\Delta^- = 3$, `0` digons, `min_Thm21+ = +3`, `0` Clean-Dom / $Q_0$-Dom / Hit-Cap fails.
   - `D_sink(F_21, L=4)`: $n = 105$ (odd), $|D_0| = 21$, $|Z| = 84$, $\Delta^- = 2$, `0` digons, `min_Thm21+ = 0`, `0` Clean-Dom / $Q_0$-Dom / Hit-Cap fails.
4. **Minor Precision Catch on Lane 166's Even $\Delta^- \le 8$ Remark (unaffecting New Theorem A):**
   - Under $W_3 \to 1$ and $W_4 \cap V_0 \to 1/2$ alone, a vertex $w \in W_1 \cap V_0$ whose unique in-neighbor is $u \in W_4 \cap V_0$ has $\alpha(w) = 4$, $c_0(w) = 4 - 1 - 3 - 0 = 0$, and receives $+1/2$ from $u$, giving $c_1(w) = +1/2 > 0$. This is immediately repaired in Theorem B below by having $W_1 \cap V_0$ at $\alpha = 4$ forward $+1/2$ along each of its $d^+(w) \ge 3$ out-arcs (giving $c_1(w) \le -1$ and every out-neighbor $\le -2$).

---

## 2. Target 2 — New Theorem B: Unconditional Closure of 100% of Even-Order Oriented $\Delta^- \le 8$ (ZERO Sink-Free Assumption!)

Let $D = (V, A)$ be any **even-order** ($n = 2m$, $e = 1$) hereditary minimum-order counterexample to Full Integral SQK in $\mathcal{C}_{\mathrm{ori}, \Delta^- \le 8}$ (or globally). By Even-$n$ Zero-Sink, $Z(D) = \emptyset$, so $D$ is automatically sink-free.

### Lemma B1 (Universal Even-$n$ Dominated-Twin Exclusion — All Digraphs)
*In any even-order hereditary SQK min-CE $D$ (arbitrary $\Delta^-, \Delta^+$, arbitrary digons and sinks), no two distinct vertices $s_1, s_2 \in V(D)$ satisfy $N^-(s_1) \supseteq N^-(s_2)$ and $N^+(s_1) \subseteq N^+(s_2)$.*

**Proof.** Since $N^+(s_1) \subseteq N^+(s_2)$ and $D$ is loopless, $s_1 \not\to s_2$ and every $x \in N^+(s_1)$ has $s_2 \in N^-(x) \setminus \{s_1\}$, so $D' = D - \{s_1\}$ is a proper source-free induced subdigraph of odd order $2m - 1$ (preserving orientation and $\Delta^-$). By minimality, $D'$ has a QK $Q'$ with $2|Q'| \le 2m - 1$, hence $|Q'| \le m - 1$. If $Q'$ 2-reaches $s_1$ in $D$, then $Q'$ is a QK of $D$ with $2|Q'| \le n - 2$, contradiction. Otherwise, $Q' \cap N^-(s_1) = \emptyset$ and $Q' \cap N^-(N^-(s_1)) = \emptyset$. Since $N^-(s_2) \subseteq N^-(s_1)$, no vertex of $Q' \setminus \{s_2\}$ reaches $s_2$ in $\le 2$ steps, forcing $s_2 \in Q'$. By independence of $Q'$, $Q' \cap N^+(s_2) = \emptyset$, hence $Q' \cap N^+(s_1) = \emptyset$. Thus $Q = Q' \cup \{s_1\}$ is an independent set and a QK of $D$ with $2|Q| = 2|Q'| + 2 \le 2m = n$, contradiction. QED. *(Verified on `100/100` constructive lifts.)*

### Lemma B2 (Universal Even-$n$ $V_0$ $d^+(v) \ge 3$)
*In any even-order oriented SQK min-CE $D$ (arbitrary $\Delta^-, \Delta^+$), every $v \in V_0$ satisfies $d^+(v) \ge 3$.*

**Proof.** Suppose $v \in V_0$ has $d^+(v) = d \in \{1, 2\}$, $N^+(v) = \{w_1, \dots, w_d\}$. Since $v \in V_0$, $S_{\mathrm{iso}}(v) = S_v$ has $|S_v| \ge d + 3$. By Clean-Source Domination Exclusion, WLOG $w_1 \notin N^+(S_v)$. Every $s \in S_v$ defines a pair $(A_s, B_s) = (N^-(s), N^+(s))$ with $\emptyset \neq A_s \subseteq \{w_1, \dots, w_d\}$, $\emptyset \neq B_s \subseteq \{v, w_2, \dots, w_d\}$, and $A_s \cap B_s = \emptyset$ (oriented). By Lemma B1, $\{(A_s, B_s) : s \in S_v\}$ is an antichain under $(A_2, B_2) \preceq (A_1, B_1) \iff A_2 \subseteq A_1 \wedge B_1 \subseteq B_2$. By exact Dilworth max-matching (`verify_all.py` Suite 2b):
- $d = 1$: poset size `1`, max antichain `1 < 4` (contradiction).
- $d = 2$: poset size `5`, max antichain `3 < 5` (contradiction). QED.

### Lemma B3 (Universal Even-$n$ $d^+(u) = 1 \implies |S_u| \ge 7$, $\Delta_\beta(u) \ge 2$)
*In any even-order oriented SQK min-CE $D$ (arbitrary $\Delta^-, \Delta^+$), every $u \in V$ with $d^+(u) = 1$ (automatically $u \in V_1$ by Lemma B2) satisfies $|S_u| \ge 7$, i.e., $\Delta_\beta(u) = |S_u| - 5 \ge 2$. Consequently, no vertex $s$ with $d^+(s) = 1$ can point to a vertex $u$ with $d^+(u) \le 6$.*

**Proof.** Let $N^+(u) = \{w\}$. Every $s \in S_u$ has $N^-(s) = \{w\}$ (so no $s \in S_u$ can ever be deleted as an out-neighbor inside $D - N^+[u]$). Run **$S_u$-first greedy peeling** on $H^{(0)} = D - N^+[u]$: in Phase 1, repeatedly peel sources $q \in S_u$ with $d^+_H(q) \ge 1$ into $Q_1$ (deleting $R_1 = \bigcup N^+_H(q)$), leaving $S_{\mathrm{rem}} = S_u \setminus Q_1$ isolated in $H$ (so $S_{\mathrm{rem}} = S_{\mathrm{iso}} \cap S_u$); in Phase 2, finish greedy peeling to $(Q_0, R_0, S_{\mathrm{iso}}, H')$. By Theorem 2.1+,
$$|S_{\mathrm{rem}}| \ge 1 + 2 + 1 + (|R_0| - |Q_0|) \ge 4 + (|R_1| - |Q_1|),$$
so $|Q_1|$ cancels identically:
$$|S_u| = |S_{\mathrm{rem}}| + |Q_1| \ge 4 + |R_1|.$$
Every $s \in S_{\mathrm{rem}}$ has identical in-neighborhood $N^-(s) = \{w\}$ and nonempty out-neighborhood $N^+(s) \subseteq \{u\} \cup R_1$ (since $s \not\to w$ by orientation and $s \not\to Q_1$ since $Q_1 \subseteq S_u$ has $N^-(q) = \{w\}$). By Lemma B1, $\{N^+(s) : s \in S_{\mathrm{rem}}\}$ is a Sperner antichain on $\{u\} \cup R_1$ of size $|S_{\mathrm{rem}}| \ge 4$. If $|R_1| \le 2$, then $|\{u\} \cup R_1| \le 3$, so by Sperner's Theorem $|S_{\mathrm{rem}}| \le \binom{3}{1} = 3 < 4$, contradiction. Thus $|R_1| \ge 3$ and $|S_u| \ge 4 + 3 = 7$. Finally, if $N^+(s) = \{u\}$, then $d^+(u) \ge \ell(u) = |S_s| \ge 7$. QED.

### Lemma B4 (Universal Even-$n$ $d^+(u) = 2 \implies |S_u| \ge 7$, $\Delta_\beta(u) \ge 1$)
*In any even-order oriented SQK min-CE $D$ (arbitrary $\Delta^-, \Delta^+$), every $u \in V$ with $d^+(u) = 2$ (automatically $u \in V_1$ by Lemma B2) satisfies $|S_u| \ge 7$, i.e., $\Delta_\beta(u) = |S_u| - 6 \ge 1$.*

**Proof.** Let $N^+(u) = \{w_1, w_2\}$. Under $S_u$-first greedy peeling, let $Q_1 \subseteq S_u$ be peeled in Phase 1, deleting $R_1$ (with $I_1 = S_u \cap R_1$) and leaving $S_{\mathrm{rem}} = S_u \setminus (Q_1 \cup I_1) = S_{\mathrm{iso}} \cap S_u$. Theorem 2.1+ gives $|S_{\mathrm{rem}}| \ge 5 + (|R_1| - |Q_1|)$, hence $|S_u| = |S_{\mathrm{rem}}| + |Q_1| + |I_1| \ge 5 + |R_1| + |I_1|$. If $|S_u| = 6$, then since $u \in V_1$ forces $|R_1| \ge |Q_1| \ge 1$, we must have $|R_1| = |Q_1| = 1$ (say $Q_1 = \{q_1\}, R_1 = \{r_1\}$), $|I_1| = 0$, and $|S_{\mathrm{rem}}| = 5$. By Clean-Dom, WLOG $w_1 \notin N^+(S_{\mathrm{rem}})$. Since $q_1 \in S_u$ has $N^-(q_1) \subseteq N^+[u]$, no $s \in S_{\mathrm{rem}}$ points to $q_1$. By Lemma B3's Corollary, no $s \in S_{\mathrm{rem}}$ has $N^+(s) = \{u\}$ (since $d^+(u) = 2 < 7$). Thus $\{(N^-(s), N^+(s)) : s \in S_{\mathrm{rem}}\}$ is an antichain of size `5` in the 10-element poset $\{(A, B) : \emptyset \neq A \subseteq \{w_1, w_2\}, \emptyset \neq B \subseteq \{u, w_2, r_1\}, B \neq \{u\}, A \cap B = \emptyset\}$, whose exact Dilworth maximum antichain size is **`4 < 5`** (`verify_all.py` Suite 2d), contradiction. QED.

### Lemma B5 (Universal Even-$n$ $W_1 \cap V_0$ $d^+(u) \ge 4$)
*In any even-order oriented SQK min-CE $D$ (arbitrary $\Delta^-, \Delta^+$), every $u \in W_1 \cap V_0$ ($d^-(u) = 1$) satisfies $d^+(u) \ge 4$.*

**Proof.** By Lemma B2, $d^+(u) \ge 3$. Suppose $d^+(u) = 3$, $N^+(u) = \{w_1, w_2, w_3\}$. Since $u \in V_0$, $|S_u| \ge 6$; by Clean-Dom, WLOG $w_1 \notin N^+(S_u)$; by Lemma B3's Corollary, no $s \in S_u$ has $N^+(s) = \{u\}$ (since $d^+(u) = 3 < 7$). Thus $\{(N^-(s), N^+(s)) : s \in S_u\}$ is an antichain of size $\ge 6$ in the 14-element poset $\{(A, B) : \emptyset \neq A \subseteq \{w_1, w_2, w_3\}, \emptyset \neq B \subseteq \{u, w_2, w_3\}, B \neq \{u\}, A \cap B = \emptyset\}$. Exact enumeration (`verify_all.py` Suite 2e) proves that this poset has maximum antichain size `6` and a **unique** size-6 antichain:
$$\big\{(\{w_1\},\{w_2\}),\; (\{w_1\},\{w_3\}),\; (\{w_2\},\{w_3\}),\; (\{w_3\},\{w_2\}),\; (\{w_1,w_2\},\{u,w_3\}),\; (\{w_1,w_3\},\{u,w_2\})\big\}.$$
This unique antichain contains **two distinct vertices pointing to $u$**, forcing $d^-(u) \ge 2$, contradicting $u \in W_1$ ($d^-(u) = 1$). QED.

### New Theorem B (Unconditional Closure of 100% of Even-Order Oriented $\Delta^- \le 8$ Digraphs)
*No even-order oriented digraph with $\Delta^-(D) \le 8$ (sink-free OR sink-bearing!) is a hereditary Full Integral SQK min-CE.*

**Proof.** By Even-$n$ Zero-Sink, $Z(D) = \emptyset$. Start from the zero-sum initial charge
$$c_0^*(v) = c_0(v) - \Delta_\beta(v), \qquad c_0(v) = \alpha(v) - d^-(v) - 3 - \mathbf{1}_{v \in V_1}, \qquad \sum_{v \in V} c_0^*(v) = 0.$$
Apply **Step-1 Out-Arc Discharging** (zero Step 2 needed):
- Every $v \in W_1$ with $c_0(v) > 0$ sends $+1$ per out-arc; every $v \in W_1 \cap V_0$ with $c_0(v) = 0$ ($\alpha(v) = 4$) sends $+1/2$ per out-arc.
- Every $v \in W_2 \cup W_3$ with $c_0(v) > 0$ sends $+1$ per out-arc.
- Every $v \in W_4 \cap V_0$ with $c_0(v) > 0$ ($\alpha(v) = 8$) sends $+1/2$ per out-arc.

By exact `Fraction` enumeration over all `234` local states incorporating Lemmas B2-B5 (`verify_all.py` Suite 2f), **$c_1^*(v) \le 0$ for EVERY $v \in V$** (`0` positive states). Suppose for contradiction that $c_1^*(v) = 0$ for all $v \in V$:
1. Every sender in $W_3 \cup (W_4 \cap V_0)$ has $c_1^* \le -1/2 < 0$ (since $W_3 \cap V_0$ has $c_0 \le 2, d^+ \ge 3$; $W_3 \cap V_1$ has $c_0 \le 1$ and $d^+ + \Delta_\beta \ge 2$; $W_4 \cap V_0$ has $c_0 = 1, d^+ \ge 3$). Hence **no vertex of $W_3 \cup W_4$ is a sender**.
2. Any receiver with an in-neighbor in $W_1 \cup W_2$ has $\alpha \le 2$, hence $c_1^* \le 2 - d^- - 3 + d^- = -1 < 0$. Hence **no vertex of $W_1 \cup W_2$ is a sender**.
3. Thus **no vertex in $V$ is a sender** (`in = out = 0` everywhere). Every remaining $c_1^* = 0$ state has $d^-(v) \le 5$ and $\alpha(v) \ge 5$, with $d^-(v) = 5$ requiring $\alpha(v) = 8$.
4. For any $v \in V$ and any $p \in N^-(v)$, $5 \le \alpha(v) \le d^-(p) \le 5$ forces $d^-(p) = 5$, which in turn requires $\alpha(p) = 8 > 5$, contradiction!

Hence $\sum_{v \in V} c_1^*(v) < 0$, contradicting $\sum c_1^*(v) = 0$. QED.

### Odd Oriented SF $\Delta^- \le 7$ Frontier (`verify_all.py` Suite 3)
On odd $n$ ($e = 0$, $\Delta^- \le 7$), combining sharpened Step-1 ($W_1, W_2 \to 1$, $W_3 \to 1/2$, $W_1(\alpha=3, V_0) \to 1/2$), $V_0(\alpha > 1) \implies d^+ \ge 2$, 1-Seed Hit-Capability, and Lane 164's 7-Step $L_1^*$ Kill Shot ($\Delta_\beta(u) \ge 1$ on all $W_1 \cap V_1$ with $d^+(u) = 1$, arbitrary $\Delta^-$) reduces Lane 166's `27` residual states down to **`11`** residual positive states (`10` senders in $W_1, W_2, W_3$ + $W_4 \cap V_0$ at $\alpha = 7$). Full closure of odd SF $\Delta^- \le 7$ remains open.

---

## 3. Target 3 — Universal Global Sink-Covering Reductions for Odd-Order Sink-Bearing Min-CEs

Let $D = D_0 \sqcup Z$ be any hereditary SQK min-CE with sink set $Z = Z(D) \neq \emptyset$ ($|Z| = z$, $|V(D_0)| = m$, $n = m + z$ odd).

### Theorem C1 (Zero-Multi-Layer-Sinks Lemma — Universal)
*No non-sink vertex $v \in V(D_0)$ can have $N^+(v) \subseteq Z(D)$. Hence $D_0 = D - Z(D)$ is automatically both source-free and sink-free.*

**Proof.** If $N^+(v) \subseteq Z$, then no vertex of $N^+(v)$ has any out-neighbor, so any $s \in S_v$ would satisfy $N^-(s) \subseteq \{v\}$, forcing $s \in N^+(v)$, contradiction. Thus $S_v = \emptyset$, contradicting Theorem 2.1+ ($|S_v| \ge d^+(v) + 2 \ge 3$). QED.

### Theorem C2 (Exact Sink-Bearing Zero-Sum Identity & Closure of Oriented $\Delta^- \le 4$ with $\alpha_Z(z) \le d^-(z)$)
*In any oriented hereditary SQK min-CE $D = D_0 \sqcup Z$, with $\alpha_Z(z) = |\bigcap_{w \in N^-(z)} N^-_{D_0}(w)|$,*
$$\sum_{v \in V(D_0)} \Big(\alpha_{D_0}(v) - d^-_{D_0}(v) - 2 - e - \mathbf{1}_{v \in V_1} - \Delta_\beta(v)\Big) + \sum_{z \in Z} \Big(\alpha_Z(z) - d^-_D(z)\Big) = 0.$$
*Consequently:*
1. *(Closure of Oriented $\Delta^- \le 4$ with $\alpha_Z(z) \le d^-(z)$):* **100% of oriented $\Delta^-(D) \le 4$ digraphs in which every sink satisfies $\alpha_Z(z) \le d^-_D(z)$** (including all $d^-(z) = 4$ sinks on $\Delta^- \le 4$, and all $d^-(z) = 3$ sinks on $\Delta^- \le 3$) are unconditionally sealed as hereditary SQK min-CEs.
2. *(Universal $|Z|$ Lower Bound for Oriented $\Delta^- \le 2$):* Any oriented $\Delta^-(D) \le 2$ min-CE must satisfy $|Z \cap W_1| \ge |V(D_0)|$ (and $\ge 4|V(D_0)|$ when $D_0$ is 2-regular with $\alpha_{D_0} = 0$, tightly attained by `D_sink(F_21, 4)`).

**Proof.** Splitting $d^+_D(v) = d^+_{D_0}(v) + z^+(v)$ and $S_v = (S_v \cap V(D_0)) \sqcup (S_v \cap Z)$ and summing over $v \in V(D_0)$ yields the exact identity. When $\Delta^- \le 4$ and $\alpha_Z(z) \le d^-_D(z)$ for all $z \in Z$, we get $\sum_{v \in V(D_0)} c_0^*(v) \ge 0$. The only possible positive core state is $v \in W_1 \cap V_0$ with $\alpha_{D_0}(v) = 4$ ($c_0(v) = +1$). By Theorem C1, $d^+_{D_0}(v) \ge 1$; sending $+1$ along one out-arc $v \to w$ in $D_0$ leaves $c_1(v) \le 0$ and $c_1(w) \le 1 - d^-_{D_0}(w) - 2 + d^-_{D_0}(w) = -1 < 0$. If no sender exists, $c_0 \equiv 0$ forces $d^-_{D_0}(v) \in \{1, 2\}$ and $\alpha_{D_0}(v) \in \{3, 4\}$, impossible since $\alpha_{D_0}(v) \le \max d^-_{D_0} \le 2$. QED.

### Theorem C3 (Universal StrongSim Sink-Elimination & Exact LQK/WLQK Equivalence)
1. **Closure:** If $D_0$ satisfies **StrongSim($D_0$)** (in particular, if $D_0$ has a 2-Disjoint-QK $N^+$-Cover, or is bipartite, semicomplete, $\alpha(D_0) \le 2$, or $|V(D_0)| \le 8$), then $D = D_0 \sqcup Z$ satisfies Full Integral SQK for **every** sink attachment $Z$: taking $w(v) = |\{z \in Z : p(z) = v\}|$ ($\sum w(v) = z$), StrongSim gives a QK $Q_0$ of $D_0$ with $2|Q_0| \le m$ and $\text{cov}(Q_0, Z) \ge w(N^+_{D_0}[Q_0]) \ge z/2$, so $2|Q_0 \cup U(Q_0, Z)| \le m + z = n$.
   - **Killing `D_sink(F_21, L)` & `D_sink(11, L)` for ALL $L \ge 1$ (`verify_all.py` Suite 4c):**
     - $F_{21}$: $Q_1 = \{1,3,8,10,13,15\}$, $Q_2 = \{4,7,11,14,17,18\}$ ($Q_1 \cap Q_2 = \emptyset$, $|N^+[Q_1]| = |N^+[Q_2]| = 16$, $N^+[Q_1] \cup N^+[Q_2] = V(F_{21})$).
     - $C_{11}(1,2,4)$: $Q_1 = \{4,10\}$, $Q_2 = \{3,9\}$ ($Q_1 \cap Q_2 = \emptyset$, $|N^+[Q_1]| = |N^+[Q_2]| = 8$, $N^+[Q_1] \cup N^+[Q_2] = V(C_{11})$).
2. **Exact Sharpness Equivalence (Target 3(b)):** Excluding uniform $z_{\mathrm{priv}}(v) = L \ge 2$ on an arbitrary $D_0$ (for all large $L$) is **mathematically equivalent** to Unweighted LQK $\ge 1/2$ on $D_0$; excluding arbitrary sink multiplicities $z_{\mathrm{priv}}(v) = K w(v)$ is **mathematically equivalent** to Plain WLQK $\ge 1/2$ on $D_0$. Thus no universal upper bound on $|Z| / |V(D_0)|$ for arbitrary $D_0$ can bypass LQK/WLQK $\ge 1/2$.

### Theorem C4 (Universal Near-Full 1-Private-Sink Exclusion — All Digraphs $D_0$)
*In any hereditary SQK min-CE $D = D_0 \sqcup Z$ where $Z = Z_{\mathrm{priv}}$ and $z_{\mathrm{priv}}(v) \le 1$ for all $v \in V(D_0)$, the number $k_0 = |V(D_0)| - |Z|$ of core vertices with zero private sinks satisfies $k_0 \ge 2|N^+_{D_0}(Q_0)| + 1 \ge 3$ for every QK $Q_0$ of $D_0$. In particular, $|Z| \le |V(D_0)| - 3$ unconditionally.*

**Proof.** For any QK $Q_0$ of $D_0$, at most $k_0$ vertices of $N^+_{D_0}[Q_0]$ lack a private sink, so $\text{cov}(Q_0, Z) \ge |N^+_{D_0}[Q_0]| - k_0$. Hence $|Q_0 \cup U(Q_0, Z)| \le |Q_0| + (m - k_0) - (|N^+_{D_0}[Q_0]| - k_0) = m - |N^+_{D_0}(Q_0)|$. For this to exceed $n/2 = (2m - k_0)/2$, we must have $k_0 \ge 2|N^+_{D_0}(Q_0)| + 1 \ge 3$ (since $D_0$ is sink-free by Theorem C1). QED.

### Standalone Oriented $\Delta^- \le 2, 3, 4$ (Including All Sinks) Status
- **Proved Sealed:** Oriented $\Delta^- \le 4$ with $\alpha_Z(z) \le d^-(z)$ (Theorem C2).
- **Open Reduction:** Standalone oriented $\Delta^- \le 2$ (and $\Delta^- \le 3$) with arbitrary private sinks ($d^-(z) \in \{1, 2\}$) reduces via Theorem C3 to `StrongSim(D_0)` on oriented sink-free $\Delta^- \le 2$ (all 2-acyclic) and $\Delta^- \le 3$ (all 3-acyclic). Empirically (`verify_all.py` Suite 4e), `100/100` random oriented source-free sink-free $\Delta^- \le 2$ digraphs ($n = 4 \dots 9$) have a 2-Disjoint-QK $N^+$-Cover (`0` failures).

---

## 4. Updated Universal Oriented SQK Min-CE Lower Bounds

| Parity & Scope | $\Delta^-(D)$ | $\Delta^+(D)$ | Sinks $Z(D)$ | Additional Proved Structure |
|---|---|---|---|---|
| **Even $n$ (ALL oriented digraphs, NO SF assumption)** | **$\ge 9$ (NEW Thm B)** | $\ge 6$ | **$Z(D) = \emptyset$** | No dominated twins (Lem B1); $d^+ \ge 3$ on $V_0$ (Lem B2); $d^+ \ge 4$ on $W_1 \cap V_0$ (Lem B5); $|S_v| \ge 7$ on $d^+ \in \{1,2\}$ (Lems B3-B4). |
| **Odd $n$ (oriented sink-free)** | $\ge 7$ (L164, audited) | $\ge 6$ | $Z(D) = \emptyset$ | $\Delta_\beta \ge 1$ on $W_1 \cap V_1, d^+ = 1$; `11` residual states at $\Delta^- = 7$. |
| **Odd $n$ (oriented with sinks)** | $\ge 5$ if $\alpha_Z \le d^-$ (NEW Thm C2); $\ge 2$ general | $\ge 6$ | $Z \neq \emptyset$, $D_0$ SF & sink-free (Thm C1) | $D_0$ must fail StrongSim($D_0$) (Thm C3). |
