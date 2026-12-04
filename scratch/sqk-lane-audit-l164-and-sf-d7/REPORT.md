# SQK Lane 166: Independent Audit of Lane 164, Even-Order Oriented $\Delta^- \le 7$ Closure, and Sink-Bearing / $\Delta^- \le 7$ Discharging Frontiers

**Directory:** `scratch/sqk-lane-audit-l164-and-sf-d7/` (zero tracked repository or Lean files modified).
**Verification:** `python3 scratch/sqk-lane-audit-l164-and-sf-d7/verify_all.py` (5/5 exact integer & `fractions.Fraction` suites, exit code 0).

---

## Executive Summary

1. **Target 1 — Independent Audit of Lane 164 (`sc_82f058d521de0879b5c1653495869afa0c403b94cab62fe9668909e2197f080a`):** **100% AIRTIGHT.**
   - Independently re-proved and verified Theorems 2.1, 2.3, 2.4 and Lemma 2.2 from scratch.
   - Documented two technical sharpenings that make the proof completely self-contained:
     - **(i) $Q_0$-Domination Exclusion** ($N^+(v) \not\subseteq N^+(Q_0(v))$, verified on `100/100` constructive lifts): directly seals $z \not\to w$ in Theorem 2.3's 7-step $L_1^*$ Kill Shot (since $z \in Z_1$ is peeled into $Q_0(u)$, not $S_{\mathrm{iso}}(u) \cup I_{\mathrm{cov}}(u)$).
     - **(ii) Overlap check $w_1(u) = w_2(u')$ in Theorem 2.4 Case 1 ($L_2^* \neq \emptyset$):** since $u \notin S_{u'}$ occupies one of the $\le 2$ non-$S_{u'}$ in-neighbor slots of $w_1(u)$, at most one $u' \in L_2^*$ can send Rule 2B charge to $w_1(u)$, preserving $c_2^*(w_1(u)) \le -2 + 1 = -1 < 0$.
   - **Exact Hereditary Scope Confirmed:** Every inductive QK lift invokes SQK only on proper source-free induced subdigraphs $H', H'' \subsetneq D$ (which remain oriented with $\Delta^- \le 6$, though they may contain sinks). Thus Lane 164 proves unconditionally that **no oriented sink-free $\Delta^- \le 6$ digraph can be a minimum-order counterexample in the hereditary class $\mathcal{C}_{\mathrm{ori}, \Delta^- \le 6}$ (or globally)**. Standalone closure of $\mathcal{C}_{\mathrm{ori}, \Delta^- \le 6}$ (including sinks) reduces strictly to odd-order sink-bearing digraphs.

2. **Target 2A — NEW THEOREM A (Unconditional Closure of 100% of Even-Order Oriented $\Delta^- \le 7$ Digraphs — ZERO Sink-Free Assumption):**
   - Combining Lane 149 New Theorem 2 (even-$n$ min-CEs have $Z(D) = \emptyset$) with exact `Fraction` Step-1 discharging (`984` sender + `644` receiver states, `max_recv_c1 = -1/2 < 0`, exact 2 residual classes $L_1^{*,\text{e7}}, L_2^{*,\text{e7}}$ at $c_1 = +1$), the even-$n$ $L_2^*$ Dichotomy ($|S_u| \ge 5 \implies d^-(w_2) \ge 6, k \le 2, c_2(w_2) \le -1 < 0$), and the even-$n$ 7-Step $L_1^*$ Kill Shot ($\Delta\beta = 0 \implies 5$ exact twins $\implies |S_{\mathrm{iso}}(s_1)| \le 2 < 4$), we prove unconditionally that **NO even-order oriented digraph with $\Delta^-(D) \le 7$ (sink-free OR sink-bearing!) can be a hereditary Full Integral SQK min-CE**.

3. **Target 2B — Exact Discharging Frontier at $\Delta^- = 7 + e$ (Odd SF $\Delta^- \le 7$ & Even SF $\Delta^- \le 8$):**
   - At $\Delta^- = 7 + e$, Step-1 discharging hits a sharp phase transition: $W_1$ develops $c_1 = +2$ states and $W_2$ develops $c_1 = +1$ states (on odd $\Delta^- \le 7$: `27` residual senders; on even $\Delta^- \le 8$ with sharpened $W_3 \to 1$, $W_4 \cap V_0 \to 1/2$: `0` residual receivers, `8` residual senders).
   - A 30-second C++17 SA probe (`sa_odd_sf_d7.cpp`, `82,201` evaluations across $n \in \{19, 25, 29, 31, 35, 39\}$) found **0 odd oriented sink-free $\Delta^- \le 7$ witnesses** passing Full Theorem 2.1+ and Clean-Dom (global best deficit `95` at $n = 19$, rising to `209` at $n = 39$).

4. **Target 2C — Odd-Order Sink-Bearing Sharpness Obstruction (Down to $\Delta^- = 2$!):**
   - Constructed two explicit odd-order sink-bearing oriented certificates:
     - `D_sink(11, L=4)`: $n = 55$ odd, $\Delta^- = 3$, $\Delta^+ = 7$, $|Z| = 44$, `min_Thm21+_margin = +3`, `0` Clean-Dom fails, `0` $Q_0$-Dom fails (yet explicit QK $|Q| = 14 \ll 27$).
     - `D_sink(F_21, L=4)`: $n = 105$ odd, $\Delta^- = 2$, $\Delta^+ = 6$, $|Z| = 84$, `min_Thm21+_margin = 0`, `0` Clean-Dom fails, `0` $Q_0$-Dom fails (yet explicit QK $|Q| = 22 \ll 52$).
   - **Consequence:** Pure local non-sink discharging (Full Theorem 2.1+ + Clean-Dom + $Q_0$-Dom) **cannot** close odd-order sink-bearing oriented digraphs even at $\Delta^- = 2$ (hence cannot close standalone hereditary oriented $\Delta^- \le 5$ or $\Delta^- \le 6$ without global sink-deletion / uncovered-sink machinery).

5. **Target 3 — Sharpest Achievable Minimum-Degree Bounds for Global Oriented SQK Min-CEs:**
   - **Odd $n$ (sink-free):** $\Delta^-(D) \ge 7$ (Lane 164, audited) and $\Delta^+(D) \ge 6$ (Lane 125).
   - **Even $n$ (ALL oriented digraphs, no sink-free assumption):** $\Delta^-(D) \ge 8$ (**NEW Theorem A**), $\Delta^+(D) \ge 6$, and $Z(D) = \emptyset$ (Lane 149).

---

## 1. Independent Audit of Lane 164 (`sc_82f058d521de0879b5c1653495869afa0c403b94cab62fe9668909e2197f080a`)

Let $\mathcal{C}$ be a hereditary class of finite loopless digraphs, and let $D = (V, A) \in \mathcal{C}$ be a minimum-order source-free counterexample to SQK in $\mathcal{C}$ of order $n$, with parity bit $e = 1$ if $n$ is even and $e = 0$ if $n$ is odd. For any non-sink $v \in V$ and any greedy peeling of non-isolated sources of $H^{(0)}(v) = D - N^+[v]$, we obtain the partition
$$V(D) = \{v\} \sqcup N^+(v) \sqcup R_0 \sqcup I_{\mathrm{cov}} \sqcup S_{\mathrm{iso}} \sqcup V(H')$$
where $Q_0 \subseteq R_0$ are the peeled non-isolated sources ($|R_0| \ge 2|Q_0|$), $I_{\mathrm{cov}} = \{s \text{ isolated in } H^{(k)} : N^-(s) \cap R_0 \neq \emptyset\}$, $S_{\mathrm{iso}} = \{s \text{ isolated in } H^{(k)} : N^-(s) \subseteq N^+(v)\} \subseteq S_v$, and $H'$ is source-free. Full Theorem 2.1+ states:
$$|S_{\mathrm{iso}}| \ge d^+(v) + 2 + e + (|R_0| - 2|Q_0|) + |I_{\mathrm{cov}}|.$$

### 1.1 Audit of Theorem 2.1: Universal $(S_{\mathrm{iso}} \cup I_{\mathrm{cov}})$ Clean-Source Domination Exclusion
**Statement:** For every non-sink $v \in V$ and every greedy peeling of $D - N^+[v]$, $N^+(v) \not\subseteq N^+(S_{\mathrm{iso}} \cup I_{\mathrm{cov}})$.

**Independent Proof & Audit Check:**
- Suppose $N^+(v) \subseteq N^+(U)$ where $U = S_{\mathrm{iso}} \cup I_{\mathrm{cov}}$. Let $A \subseteq U$ be inclusion-minimal with $N^+(v) \subseteq N^+(A)$; then $1 \le |A| \le d^+(v)$.
- $U$ is independent and has zero arcs in either direction to $Q_0 \cup V(H')$. Note also that since $I_{\mathrm{cov}} \subseteq H^{(0)} = D - N^+[v]$, no vertex of $I_{\mathrm{cov}}$ has $v$ as an in-neighbor; hence every $s \in I_{\mathrm{cov}}$ has $N^-(s) \cap R_0 \neq \emptyset$ and is 2-reached by $Q_0$. Every $s \in S_{\mathrm{iso}}$ has $N^-(s) \subseteq N^+(v) \subseteq N^+(A)$ and is 2-reached by $A$.
- Let $Q_{H'}$ be a small QK of $H'$ ($2|Q_{H'}| \le |V(H')|$). Then $Q_{\mathrm{cand}} = A \cup Q_0 \cup Q_{H'}$ is independent and 2-reaches $V(D) \setminus \{v\}$.
  - **Case A** ($v$ has an in-neighbor in $A \cup Q_0 \cup N^+(v) \cup R_0 \cup Q_{H'}$): $Q = Q_{\mathrm{cand}}$ is a QK of $D$ with $2|Q| \le n - 3 - e < n$.
  - **Case B** (not Case A, and $v$ has an in-neighbor in $V(H')$): $H'' = D[V(H') \cup \{v\}] \subsetneq D$ is source-free and lies in $\mathcal{C}$. Taking a small QK $Q_{H''}$ of $H''$, $Q = A \cup Q_0 \cup Q_{H''}$ is independent (no arcs between $A \cup Q_0$ and $V(H') \cup \{v\}$) and 2-reaches $V(D)$ with $2|Q| \le n - 2 - e < n$.
  - **Case C** (neither A nor B): since $D$ is source-free, $v$ has an in-neighbor $u \in U \setminus A$. Then $Q = A \cup \{u\} \cup Q_0 \cup Q_{H'}$ is independent and 2-reaches $V(D)$ with $2|Q| \le n - 1 - e < n$.
- **Verified constructively** on `200/200` adversarial digraphs (arbitrary digons & sinks, odd & even $n$; Cases `A=110, B=34, C=56`), all yielding valid QKs with $2|Q| \le n - 1 - e$. **Verdict: 100% airtight.**

### 1.2 Sharpening Lemma: Universal $Q_0$-Domination Exclusion
**Statement:** For every non-sink $v \in V$ and every greedy peeling of $D - N^+[v]$, $N^+(v) \not\subseteq N^+(Q_0(v))$.

**Proof:** If $N^+(v) \subseteq N^+(Q_0)$, then $Q_0$ 1-reaches $N^+(v)$ and therefore 2-reaches every $s \in S_{\mathrm{iso}}$ (as well as $R_0 \cup I_{\mathrm{cov}}$). If $Q_0 \cup Q_{H'}$ has an arc to $v$, then $Q = Q_0 \cup Q_{H'}$ is a QK of $D$ with $2|Q| \le n - 1 - d^+(v) - |S_{\mathrm{iso}}| < n$; otherwise $Q = \{v\} \cup Q_0 \cup Q_{H'}$ is independent and a QK of $D$ with $2|Q| \le n + 1 - d^+(v) - |S_{\mathrm{iso}}| \le n - 1 < n$. Verified on `100/100` constructive lifts in Suite 1.

### 1.3 Audit of Step-1 Discharging, Lemma 2.2, Theorem 2.3, and Theorem 2.4 (Odd SF $\Delta^- \le 6$)
- **Step-1 Exact `Fraction` Discharging:** Starting from the exact zero-sum charge
  $$c_0^*(v) = c_0(v) - \Delta\beta(v), \qquad c_0(v) = \alpha(v) - d^-(v) - 2 - e - \mathbf{1}_{v \in V_1},$$
  where $\alpha(v) = |\{x : v \in S_x\}| \le \min_{w \in N^-(v)} d^-(w)$ and $\Delta\beta(v) = |S_v| - (d^+(v) + 2 + e + \mathbf{1}_{v \in V_1}) \ge 0$, every $u \in W_1 \cup W_2$ with $c_0(u) > 0$ sends $+1$ per out-arc, every $u \in W_3 \cap V_0$ with $c_0(u) > 0$ sends $+1/2$ per out-arc, and (for $e = 0$) every $u \in W_1 \cap V_0$ with $d^-(p(u)) = 3$ forwards $+1/2$ per out-arc. Exhaustive exact `Fraction` verification (`657` sender + `406` receiver states, Suite 2) confirms `0` residual receivers (`max_recv_c1 = 0`) and exact residual positive set $L^* = L_1^* \sqcup L_2^*$ at $c_1 = +1$:
  - $L_1^* = \{u \in W_1 : d^-(p(u)) = 6,\; u \in V_1,\; d^+(u) = 1\}$,
  - $L_2^* = \{u \in W_1 : d^-(p(u)) = 6,\; u \in V_0,\; d^+(u) = 2\}$.
- **Lemma 2.2 ($L_2^*$ Dichotomy + Rule 2B):** For $u \in L_2^*$ with $N^+(u) = \{w_1, w_2\}$, $|S_u| \ge 4$ and $p(u) \notin S_u$ (since $d^-(p(u)) = 6 > 3$). Orientedness partitions $S_u = A_1 \sqcup A_2$ ($w_1 \to A_1 \to w_2$ and $w_2 \to A_2 \to w_1$); Theorem 2.1 forbids both non-empty, so WLOG $A_2 = \emptyset$ and $|A_1| = |S_u| \ge 4$. Hence $d^-(w_2) \ge 5$, $|N^-(w_2) \cap L_2^*| \le d^-(w_2) - |S_u| \le 2$, and $\alpha(w_2) = 0$ (since $p(u) \neq w_1$ by orientedness). Thus $c_1(w_2) \le -2$ and Rule 2B ($u \to w_2(u)$ sends $+1$) gives $c_2(w_2) \le 0$.
  - **Overlap check at $w_1(u)$:** Even if $w_1(u) = w_2(u')$ for some $u' \in L_2^*$, $N^-(w_1(u))$ contains $S_{u'}$ (size $\ge 4$, disjoint from $L_2^*$) and $u \in L_2^*$ ($u \neq u'$ since $w_1(u) \neq w_2(u)$), leaving at most $6 - 4 - 1 = 1$ slot for $u'$. Thus $c_2^*(w_1(u)) \le -2 + 1 = -1 < 0$.
- **Theorem 2.3 (7-Step $L_1^*$ Kill Shot):** Suppose $u \in L_1^*$ ($N^+(u) = \{w\}$) has $\Delta\beta(u) = 0$, so $|S_u| = 4$. Since $d^-(p(u)) = 6 > 2$, $p(u) \notin S_u$, so $S_u = \{s_1, s_2, s_3, s_4\} \subseteq N^+(w) \cap W_1$. By sink-freeness and orientedness, every $s_i$ is non-isolated in $H^{(0)}(u)$. Peeling $q_1 = s_i$ forces $3 = |S_u \setminus \{s_i\}| \ge |S_{\mathrm{iso}}| \ge 3 + (|R_0| - 2|Q_0|) + |I_{\mathrm{cov}}|$, forcing $|R_0| = 2|Q_0|$ and $I_{\mathrm{cov}} = \emptyset$. Thus $d^+_D(s_i) = 1$, and all four must share the same unique out-neighbor $r_1$ (else peeling $q_1 = s_1, q_2 = s_2$ leaves $|S_{\mathrm{iso}}| \le 2 < 3$). Pivoting to $H^{(0)}(s_1) = D - \{s_1, r_1\}$, let $Z_1 = S_{s_1} \setminus \{u, w\}$. Every $z \in Z_1$ has $N^-(z) = \{r_1\}$, so after peeling $q_1 = s_1$ in $H^{(0)}(u)$, every $z \in Z_1$ becomes a source in $H^{(1)}(u)$. Since $I_{\mathrm{cov}}(u) = \emptyset$ and $|R_0(u)| = 2|Q_0(u)|$, every $z \in Z_1$ is non-isolated in $H^{(1)}(u)$ with a unique out-neighbor $y(z) \in H^{(1)}(u)$; no $z \in Z_1$ points to $u$ ($d^-(p(u)) = 6 \neq 1$), $s_1$ ($N^-(s_1) = \{w\}$), $r_1$ (oriented), or $w$ (by $Q_0$-Domination Exclusion at $u$ when $q_2 = z$ is peeled into $Q_0(u)$!). Moreover, $y(z_1) \neq y(z_2)$ for distinct $z_1, z_2 \in Z_1$ (else peeling $q_2 = z_1$ in $H^{(1)}(u)$ isolates $z_2$ into $I_{\mathrm{cov}}(u) \neq \emptyset$). Peeling all of $Z_1$ first in $H^{(0)}(s_1)$ leaves $S_{\mathrm{iso}}(s_1) \subseteq \{u, w\}$, so $|S_{\mathrm{iso}}(s_1)| \le 2 < 3$, contradiction. Hence $\Delta\beta(u) \ge 1$ and $c_1^*(u) \le 0$.
- **Theorem 2.4 (All 3 Strict-Negative Cases):** Case 1 ($L_2^* \neq \emptyset$): $c_2^*(w_1(u)) \le -1 < 0$. Case 2 ($L_2^* = \emptyset \neq L_1^*$): $c_2^*(w) = c_1^*(w) \le -1 < 0$. Case 3 ($L^* = \emptyset$): if $c_1^*(v) = 0$ everywhere, no $W_1$ sends, and a max-in-degree vertex $v^*$ ($d^-(v^*) = M$) has $c_0(v^*) \le -2$ so must receive from $S_2$ (as $S_3$-only gives $c_1(v^*) \le 1 - M/2 < 0$), forcing $v^* \in V_0$, $\alpha(v^*) = 2$, $N^-(v^*) \subseteq S_2$, and $N^-(y) = \{z_1, z_2\}$ for all $y \in N^-(v^*)$. Every $y \in S_2$ has $c_1(y) = 0 \implies \alpha(y) = 6$ (in both $V_0$ and $V_1$), forcing $d^-(z_1) = d^-(z_2) = 6$, $N^-(z_1) = N^-(z_2) = \{p_1, \dots, p_6\} \subseteq S_2$; then $p_1$ has $\{z_1, z_2\} \subseteq N^+(p_1) \implies d^+(p_1) \ge 2 \implies p_1 \in V_0$, yet $y \in S_{p_1}$ has $y \to v^* \in H^{(0)}(p_1) \implies p_1 \in V_1$, contradiction. **Verdict: 100% airtight.**

### 1.4 Exact Hereditary Scope
Every QK lift in Theorems 2.1–2.4 applies SQK only to proper source-free induced subdigraphs $H', H'' \subsetneq D$. Deleting $N^+[v]$ preserves orientedness and $\Delta^- \le 6$, but can introduce sinks. Thus Lane 164 proves unconditionally that **no oriented sink-free $\Delta^- \le 6$ digraph can be a min-CE in $\mathcal{C}_{\mathrm{ori}, \Delta^- \le 6}$ (nor in any larger hereditary class, including global SQK)**.

---

## 2. NEW THEOREM A: Unconditional Closure of 100% of Even-Order Oriented $\Delta^- \le 7$ Digraphs (Zero Sink-Free Assumption)

**Theorem A.** *Let $\mathcal{C}$ be any hereditary class of finite loopless digraphs containing $\mathcal{C}_{\mathrm{ori}, \Delta^- \le 7}$ (in particular, $\mathcal{C}_{\mathrm{ori}, \Delta^- \le 7}$ itself, all oriented digraphs, or all digraphs). Then NO even-order oriented digraph $D$ with $\Delta^-(D) \le 7$ (sink-free OR sink-bearing) can be a minimum-order source-free counterexample to Full Integral SQK in $\mathcal{C}$.*

**Proof.**
1. **Zero Sinks ($Z(D) = \emptyset$):** Since $n = |V(D)|$ is even ($e = 1$), if $D$ had a sink $z \in Z(D)$, then $D - \{z\} \in \mathcal{C}$ is source-free of odd order $n - 1$, so it has a QK $Q'$ with $|Q'| \le \frac{n-2}{2}$. Taking $Q = Q'$ (if $Q'$ 2-reaches $z$) or $Q = Q' \cup \{z\}$ (independent since $d^+(z) = 0$ and $N^-(z) \cap Q' = \emptyset$) gives a QK of $D$ of size $\le \frac{n}{2}$, contradiction. Thus $D$ is automatically sink-free.
2. **Step-1 Exact `Fraction` Discharging ($e = 1, \Delta^- \le 7$):** With $c_0(v) = \alpha(v) - d^-(v) - 3 - \mathbf{1}_{v \in V_1}$ and $\Delta\beta(v) = |S_v| - (d^+(v) + 3 + \mathbf{1}_{v \in V_1}) \ge 0$, send $+1$ per out-arc from $W_1 \cup W_2$ with $c_0 > 0$, and $+1/2$ per out-arc from $W_3 \cap V_0$ with $c_0 > 0$ (no forwarding needed on $W_1$, since $d^-(p(w)) = 3 \implies c_0(w) \le -1 \implies c_0(w) + 1/2 \le -1/2$). By exhaustive exact `Fraction` check across all `984` sender and `644` receiver states (Suite 3):
   - **Every receiver** has $c_1(w) \le -1/2 < 0$ (`0` residual receivers).
   - The **only** positive-charge vertices after Step 1 are $L_1^{*,\text{e7}} = \{u \in W_1 : d^-(p(u)) = 7, u \in V_1, d^+(u) = 1\}$ and $L_2^{*,\text{e7}} = \{u \in W_1 : d^-(p(u)) = 7, u \in V_0, d^+(u) = 2\}$, both at $c_1 = +1$.
3. **$L_2^{*,\text{e7}}$ Dichotomy & Rule 2B:** For $u \in L_2^{*,\text{e7}}$ with $N^+(u) = \{w_1, w_2\}$, Full Theorem 2.1+ ($e = 1$) gives $|S_u| \ge 2 + 2 + 1 = 5$. Since $d^-(p(u)) = 7 > 3$, $p(u) \notin S_u$; orientedness + Theorem 2.1 force all $|S_u| \ge 5$ vertices of $S_u$ to be $W_1$-children of $w_1$ pointing solely to $w_2$. Thus $d^-(w_2) \in \{6, 7\}$, $|N^-(w_2) \cap L_2^{*,\text{e7}}| \le 7 - 5 = 2$, and $\alpha(w_2) = 0$. Hence $c_1(w_2) \le -3$ and after Rule 2B ($u \to w_2(u)$ sends $+1$), **$c_2(w_2) \le -3 + 2 = -1 < 0$**.
4. **$L_1^{*,\text{e7}}$ 7-Step Kill Shot:** If $u \in L_1^{*,\text{e7}}$ had $\Delta\beta(u) = 0$, then $|S_u| = 5$, and peeling any $q_1 = s_i \in S_u$ forces $4 = |S_u \setminus \{s_i\}| \ge |S_{\mathrm{iso}}| \ge 4 + (|R_0| - 2|Q_0|) + |I_{\mathrm{cov}}|$, yielding $|R_0| = 2|Q_0|$ and $I_{\mathrm{cov}} = \emptyset$. Thus $S_u = \{s_1, \dots, s_5\}$ are 5 exact twins with $N^-(s_i) = \{w\}, N^+(s_i) = \{r_1\}$. By the exact same pivot to $s_1$, every $z \in Z_1 = S_{s_1} \setminus \{u, w\}$ has $d^+_D(z) = 1$ with pairwise distinct out-neighbors avoiding $\{u, w, s_1, r_1\} \cup Z_1$; peeling $Z_1$ first in $D - N^+[s_1]$ leaves $|S_{\mathrm{iso}}(s_1)| \le |\{u, w\}| = 2 < 4 = d^+(s_1) + 2 + e$, contradiction. Thus $\Delta\beta(u) \ge 1$ and $c_1^*(u) \le 0$.
5. **Strict Negative Witness in All 3 Cases:**
   - $L_2^{*,\text{e7}} \neq \emptyset$: $c_2^*(w_2(u)) \le -1 < 0$ directly.
   - $L_2^{*,\text{e7}} = \emptyset \neq L_1^{*,\text{e7}}$: $w \in N^+(u)$ has $c_2^*(w) = c_1^*(w) \le -2 < 0$.
   - $L^{*,\text{e7}} = \emptyset$: since every Step-1 receiver has $c_1(w) \le -1/2 < 0$, $c_1^*(v) = 0$ everywhere forces zero charge to move in Step 1, so $c_0(v) = 0$ everywhere; at a max-in-degree vertex $v^*$ ($d^-(v^*) = M$), $\alpha(v^*) \le M$ gives $c_0(v^*) \le -3 < 0$, contradiction. $\square$

---

## 3. Exact Discharging Frontier ($\Delta^- = 7 + e$) & Odd Sink-Bearing Obstruction

### 3.1 Discharging State-Space Summary (Exact `Fraction`, Suites 2–4)

| Regime | Parity $e$ | $\Delta^-$ | Sender States | Receiver States | Max Recv $c_1$ | Residual Senders | Status |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| Odd SF $\Delta^- \le 6$ | 0 | 6 | 657 | 406 | $0$ | 2 ($L_1^*, L_2^*$) | **PROVED CLOSED** (L164, audited) |
| **Even (all) $\Delta^- \le 7$** | 1 | 7 | 984 | 644 | $-1/2$ | 2 ($L_1^{*,\text{e7}}, L_2^{*,\text{e7}}$) | **PROVED CLOSED (NEW Thm A)** |
| Odd SF $\Delta^- \le 7$ (std) | 0 | 7 | 989 | 644 | $0$ | 27 ($W_1$ $c_1=+2$, $W_2$, $W_3 \cap V_1$, $W_4 \cap V_0$) | **OPEN** (0/82,201 SA; best def 95) |
| Even SF $\Delta^- \le 8$ (sharp) | 1 | 8 | 1,412 | 2,556 | $0$ | 8 (2 at $\alpha=7$, 6 at $\alpha=8$) | **OPEN** ($W_1$ $c_1=+2$, $W_2$ $c_1=+1$) |

### 3.2 Odd-Order Sink-Bearing Sharpness Certificates (Suite 5)

Attaching $L = 4$ sinks to every vertex of a diamond-free $d$-regular oriented digraph $D_0$ ($n_0$ odd) yields an odd-order oriented digraph $D_{\mathrm{sink}}(D_0, 4)$ of order $n = 5 n_0$ with $\Delta^-(D) = d$ and $|Z(D)| = 4 n_0$ in which $Q_0(v) = R_0(v) = I_{\mathrm{cov}}(v) = \emptyset$ and $|S_{\mathrm{iso}}(v)| = 4d$ at every non-sink $v \in V(D_0)$, while $d^+(v) + 2 = d + 6$:

| Certificate | Base $D_0$ | $n$ (odd) | $\Delta^-$ | $\Delta^+$ | $|Z|$ | $\min \text{Thm 2.1+ margin}$ | Clean-Dom fails | $Q_0$-Dom fails | Explicit $|Q|$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `D_sink(11, L=4)` | $\mathrm{Circ}(11, \{1, 3, 4\})$ | 55 | **3** | 7 | 44 | **+3** | **0** | **0** | $14 \ll 27$ |
| `D_sink(F_21, L=4)` | $\mathrm{Cay}(F_{21}, \{(1,0),(0,1)\})$ | 105 | **2** | 6 | 84 | **0** | **0** | **0** | $22 \ll 52$ |

These exact certificates prove that local non-sink discharging (Full Theorem 2.1+ + $(S_{\mathrm{iso}} \cup I_{\mathrm{cov}})$ Clean-Dom + $Q_0$-Dom) **cannot** close odd-order sink-bearing oriented digraphs even at $\Delta^- = 2$. Closing standalone hereditary $\mathcal{C}_{\mathrm{ori}, \Delta^- \le 5}$ or $\mathcal{C}_{\mathrm{ori}, \Delta^- \le 6}$ (including sinks) strictly requires global sink-deletion / multi-sink uncovered-count machinery.

---

## 4. Universal Oriented SQK Min-CE Lower Bounds (Target 3)

Combining all proved unconditional results:
- **Even-order oriented global / $\mathcal{C}_{\mathrm{ori}}$-min-CE (NO sink-free assumption):** $\Delta^-(D) \ge 8$ (Theorem A), $\Delta^+(D) \ge 6$ (Lane 125), and $Z(D) = \emptyset$ (Lane 149).
- **Odd-order oriented sink-free global / $\mathcal{C}_{\mathrm{ori}}$-min-CE:** $\Delta^-(D) \ge 7$ (Lane 164, audited airtight) and $\Delta^+(D) \ge 6$ (Lane 125).
- **Open Frontiers:**
  1. Odd-order oriented sink-free $\Delta^- \le 7$ (0/82,201 SA witnesses; best deficit `95`).
  2. Even-order oriented $\Delta^- \le 8$ (reduced to 8 residual sender classes).
  3. Odd-order sink-bearing oriented $\Delta^- \le 5, 6$ (requires global sink-covering bounds beyond local discharging).
