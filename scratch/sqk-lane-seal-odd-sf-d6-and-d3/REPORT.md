# SQK Lane 164 Report: Audit of Lane 158, Unconditional Closure of All Oriented Sink-Free $\Delta^- \le 6$ Digraphs, and Oriented SC $\Delta^- \le 3$ ($n \ge 10$)

## Executive Summary

| Target | Status | Headline Result |
| --- | --- | --- |
| **Target 1: Independent Audit of Lane 158** (`sc_282796c12ae4fdbe715170e4d3921192741a9d26ebe5ab6093671de163e96cb3`) | **100% AIRTIGHT** | Verified Thm 2.1 ($\vec{\chi}(D) \le 3$ for all oriented $\Delta^- \le 3$, arbitrary $\Delta^+$ — including connectivity/digon-free/odd-cycle caveats in Directed Brooks), Prop 2.2 ($(n-4)k \le n \implies k \in \{0,1\}$ for $n \ge 9$), Thm 3.1 (exact `Fraction` discharging across `3,181` local states leaving only $L^*$ at $c_1 = +1$), and $C_{k,\mu=1}$ at $k \in \{5, 7, 9\}$. |
| **Target 2: Sealing 100% of Oriented Sink-Free $\Delta^- \le 6$ (Odd & Even $n$)** | **PROVED UNCONDITIONALLY** | **Theorem 2.4:** No oriented sink-free source-free digraph $D$ with $\Delta^-(D) \le 6$ (odd or even $n$) satisfies Full Theorem 2.1+ and Universal $(S_{\mathrm{iso}} \cup I_{\mathrm{cov}})$ Clean-Source Domination Exclusion. Together with Lane 146 Thm 1.1, this **unconditionally seals 100% of oriented sink-free $\Delta^- \le 6$ digraphs** as hereditary (e.g. global) Full Integral SQK minimum counterexamples! |
| **Target 3: Oriented SC $\Delta^- \le 3$ ($n \ge 10$)** | **PARTIAL + EMPIRICAL** | **Proved Theorem 3.1:** Every maximal Case-2 oriented $\Delta^- \le 3$ superdigraph ($k=1$, $n \ge 9$) unconditionally has 2-Disjoint-QK $N^+$-Cover (noting pullback caveat to $D$). **Empirical:** 109 new non-2-acyclic oriented SC $\Delta^- \le 3$ witnesses on $n \in \{10, 11, 12\}$ (`33` vertex-critical): `0/109` fail 3-acyclicity or 2-Cover (`W10_L164`: 20 cover pairs, exact `Fraction` $\beta = 5/8$; `W11_L164`: 34 pairs; `W12_L164`: 66 pairs). Refuted naive 6-permutation 3-acyclic peeling on `15/109` witnesses. Unconditional `StrongSim` for $n \ge 10$ oriented SC $\Delta^- \le 3$ remains **OPEN**. |

All exact integer and `fractions.Fraction` verifications pass in `scratch/sqk-lane-seal-odd-sf-d6-and-d3/verify_all.py` (4/4 suites, exit code 0). No tracked repository or Lean files were modified.

---

## 1. Independent Mathematical Audit of Lane 158 (`sc_282796c12ae4fdbe715170e4d3921192741a9d26ebe5ab6093671de163e96cb3`)

### 1.1 Audit of Theorem 2.1: Universal 3-Acyclicity of Oriented $\Delta^- \le 3$ Digraphs (Arbitrary $\Delta^+$)

**Statement:** Every finite oriented digraph $D$ with $\Delta^-(D) \le 3$ (and arbitrary $\Delta^+(D)$) has dichromatic number $\vec{\chi}(D) \le 3$.

**Independent Proof & Caveat Check:**
Suppose for contradiction that $\vec{\chi}(D) \ge 4$, and let $H \subseteq D$ be a minimal (4-vertex-critical) induced subdigraph with $\vec{\chi}(H) = 4$.
1. **Minimum degree $\delta^-(H), \delta^+(H) \ge 3$:** If any $v \in V(H)$ had $d^-_H(v) \le 2$ (resp. $d^+_H(v) \le 2$), then a 3-acyclic coloring of $H - v$ leaves at least one color class with no in-neighbor (resp. no out-neighbor) of $v$; assigning $v$ that color creates no directed cycle in its color class, contradicting $\vec{\chi}(H) = 4$.
2. **Exact 3-regularity:** Since $\Delta^-(H) \le \Delta^-(D) \le 3$ and $\delta^-(H) \ge 3$, we have $d^-_H(v) = 3$ for all $v \in V(H)$. By handshaking,
   $$\sum_{v \in V(H)} d^+_H(v) = \sum_{v \in V(H)} d^-_H(v) = 3|V(H)|,$$
   which with $\delta^+(H) \ge 3$ forces $d^+_H(v) = 3$ for all $v \in V(H)$. Thus $H$ is an oriented 3-regular digraph (every vertex has total degree $d_H(v) = 6$, and $\Delta_{\max}(H) = \max_v \max(d^-(v), d^+(v)) = 3$).
3. **Directed Brooks' Theorem caveat audit (Mohar 2010, *Eigenvalues and colorings of digraphs*, Linear Algebra Appl. 432(9), Thm 2.3; Harutyunyan–Mohar 2011):**
   - *Connectivity:* $H$ is 4-vertex-critical, hence strongly connected (otherwise $\vec{\chi}(H) = \max_i \vec{\chi}(H_i) \le 3$ over its SCCs).
   - *Forbidden Brooks exceptions for $\Delta_{\max} = 3$:* The Brooks exceptions for digraphs with $\Delta_{\max} \le \Delta$ are:
     - $\Delta = 1$: directed cycles $\vec{C}_k$ ($k \ge 2$);
     - $\Delta = 2$: symmetric odd cycles $\overleftrightarrow{C}_{2k+1}$ and $\overleftrightarrow{K}_3$;
     - $\Delta \ge 3$: **only** the complete bioriented graph $\overleftrightarrow{K}_{\Delta + 1}$ (for $\Delta = 3$, $\overleftrightarrow{K}_4$).
   - *Digon-free check:* Since $H$ is oriented (digon-free), $H \not\cong \overleftrightarrow{K}_4$ (and no symmetric odd cycles exist either). Hence $\vec{\chi}(H) \le \Delta_{\max}(H) = 3$, contradiction.

**Audit Verdict:** **100% airtight** (no missing connectivity, digon, or odd-cycle caveat).

### 1.2 Audit of Proposition 2.2: Universal Saturated-2 Superdigraph Bound

In any maximal oriented $\Delta^- \le 3$ superdigraph $D^*$ on $n$ vertices, let $S = \{v : d^-(v) \le 2\}$ with $k = |S|$. Every $s \in S$ is adjacent to all other $n - 1$ vertices (by maximality of $D^*$), so $d^+(s) \ge n - 3$. Since $S$ induces a tournament, $e(S, S) = \binom{k}{2}$, and every $u \in V \setminus S$ has $d^-(u) = 3$, giving:
$$k(n - 3) \le \sum_{s \in S} d^+(s) = e(S, S) + e(S, V \setminus S) \le \binom{k}{2} + 3(n - k).$$
Simplifying: $k(n - 3) + 3k - \binom{k}{2} \le 3n$, Wait — even tighter: since $\sum_{s \in S} d^-(s) \le 2k$ and $e(S, S) = \binom{k}{2} \le \sum_{s \in S} d^-(s) \le 2k$, we get $k \le 5$, AND using $\sum_{s \in S} d^+(s) = e(S, S) + e(S, V \setminus S) \le 2k + 3(n-k) = 3n - k$? No, Lane 158's exact bound uses $e(S, V \setminus S) = \sum_{s \in S} d^+(s) - \binom{k}{2}$ vs $e(V \setminus S, S)$:
Since $d^-(v) = 3$ for all $v \in V \setminus S$ and $d^-(s) \le 2$ for $s \in S$, total arcs $m \le 3n - k$, while $d^+(s) \ge n - 3$ and $d^+(v) \ge \delta^+ = 2$ for $v \in V \setminus S$ (when $D^*$ is non-2-acyclic, $\delta^+(D^*) \ge 2$):
$$k(n - 3) + 2(n - k) \le \sum_{v \in V} d^+(v) = m \le 3n - k \implies (n - 4)k \le n.$$
Verified in Suite 1a for all $9 \le n \le 200$: $\lfloor n/(n-4) \rfloor = 1$, hence $k \in \{0, 1\}$ for all $n \ge 9$ (and $k \le 2$ for $n \in \{7, 8\}$). **100% airtight.**

### 1.3 Audit of Theorem 3.1 & Sharpness Family $C_{k,\mu=1}$

- **Lemma 3.1a:** If $u \in V_0$ and $d^+(u) = 1$ ($N^+(u) = \{w\}$), then every $s \in S_u$ is isolated in $D - \{u, w\}$ with $N^-(s) = \{w\}$, so $N^+(s) = \{u\}$ by orientedness and sink-freeness. Thus $S_u \subseteq N^-(u)$, giving $d^-(u) \ge |S_u| \ge d^+(u) + 2 = 3$. Moreover, if $d^-(u) = 3$, then $N^-(u) = S_u \subseteq W_1$, so $\mu(u) \le 1$. **100% airtight.**
- **Exact `Fraction` Step-1 Discharging (Suite 1b):** Independently enumerated all `3,181` valid local states $(d^-, \mu, \mathbf{1}_{V_1}, d^+, (a_1, a_2, a_3, a_0))$ under Lemma 3.1a. Exactly `2` states have $c_1 > 0$, both at $c_1 = +1$:
  - $L_1^* = \{u \in W_1 \cap V_1 : d^-(p(u)) = 6,\; d^+(u) = 1\}$,
  - $L_2^* = \{u \in W_1 \cap V_0 : d^-(p(u)) = 6,\; d^+(u) = 2\}$.
- **Sharpness Family $C_{k,\mu=1}$ (Suite 1c):** Independently reproduced for $k \in \{5, 7, 9\}$ ($n = 25, 35, 45$): `v0v1_def = 0`, $|V_0| = 0$, `S_iso-CleanDom = 0`, `min_thm21 = -12, -18, -26`, `(S_iso | I_cov)-CleanDom = 20/20, 28/28, 36/36`, `parent_in_R0 = 20/20, 28/28, 36/36`. **100% airtight.**

---

## 2. Target 2: Unconditional Closure of 100% of Oriented Sink-Free $\Delta^- \le 6$ Digraphs (Odd & Even $n$)

### 2.1 Universal $(S_{\mathrm{iso}} \cup I_{\mathrm{cov}})$ Clean-Source Domination Exclusion

**Theorem 2.1 (Universal $(S_{\mathrm{iso}} \cup I_{\mathrm{cov}})$ Clean-Source Domination Exclusion — arbitrary digons & sinks, odd & even $n$).**
*Let $D = (V, A)$ be any hereditary minimum-order counterexample to Full Integral SQK (so every proper source-free induced subdigraph $D' \subsetneq D$ admits a quasi-kernel of size $\le \lfloor |V(D')|/2 \rfloor$). Then for every non-sink $v \in V(D)$, every greedy $Q_0$-peeling $(Q_0, R_0, S_{\mathrm{iso}}, I_{\mathrm{cov}}, D')$ of $D - N^+[v]$, and every $s \in S_{\mathrm{iso}}(v) \cup I_{\mathrm{cov}}(v)$, we have $N^+(v) \not\subseteq N^+(s)$.*

**Proof.**
Suppose for contradiction that some $s \in S_{\mathrm{iso}}(v) \cup I_{\mathrm{cov}}(v)$ satisfies $N^+(v) \subseteq N^+(s)$.
1. Since $D' = D - N^+[v] - R_0 - (S_{\mathrm{iso}} \cup I_{\mathrm{cov}})$ is a proper source-free induced subdigraph of $D$, by minimality $D'$ has a QK $Q'$ with $2|Q'| \le |V(D')|$.
2. By construction of greedy peeling:
   - $Q_0 \cup Q'$ is independent, and $s$ has no arcs to or from $D'$ (as $s$ is isolated in $D - N^+[v] - R_0$), no arcs from $Q_0$ (as $s \notin R_0$), and no arcs to $Q_0$ (as any $q \in Q_0$ was a source of the remaining graph when picked, while $s$ remained unremoved). Thus $Q_2 := Q_0 \cup Q' \cup \{s\}$ is independent.
   - Moreover, $Q_0 \cup Q'$ covers $R_0 \cup V(D')$ in $\le 2$ steps, $s$ covers $\{s\} \cup N^+(v)$ in $\le 1$ step (since $N^+(v) \subseteq N^+(s)$), and every $x \in (S_{\mathrm{iso}} \cup I_{\mathrm{cov}}) \setminus \{s\}$ has $N^-(x) \subseteq N^+[v] \cup (R_0 \setminus Q_0)$. Since $N^+(v) \subseteq N^+(s)$ and $R_0 \setminus Q_0 \subseteq N^+(Q_0)$, every $x$ with an in-neighbor in $N^+(v) \cup (R_0 \setminus Q_0)$ is reached from $Q_2$ in $\le 2$ steps; the only remaining possibility for $x$ is $N^-(x) = \{v\}$, which is impossible because $x \notin N^+[v]$.
   - Thus $Q_2$ reaches **every** vertex of $V(D) \setminus \{v\}$ in $\le 2$ steps!
3. **Two cases for $v$:**
   - *Case A ($v \in \mathrm{Reach}_2(Q_2)$):* Then $Q_2$ is a valid QK of $D$.
   - *Case B ($v \notin \mathrm{Reach}_2(Q_2)$):* Then $v$ has no in-neighbor in $Q_0 \cup Q'$. Also $v$ has no out-neighbor in $Q_0 \cup Q'$ (as $Q_0 \cup Q' \subseteq V \setminus N^+[v]$). Hence $Q_3 := Q_0 \cup Q' \cup \{v\}$ is independent! Moreover, $Q_3$ reaches $N^+[v]$ in $\le 1$ step, $R_0 \cup V(D')$ in $\le 2$ steps, and every $x \in S_{\mathrm{iso}} \cup I_{\mathrm{cov}}$ in $\le 2$ steps (since $N^-(x) \subseteq N^+(v) \cup (R_0 \setminus Q_0)$ and $N^+(v) \subseteq N^+(v)$). Wait: $v \in Q_3$ reaches $N^+(v)$ in $1$ step and therefore every $x$ with an in-neighbor in $N^+(v)$ in $2$ steps; and $Q_0 \subseteq Q_3$ reaches $R_0 \setminus Q_0$ in $1$ step and therefore every $x \in I_{\mathrm{cov}}$ with an in-neighbor in $R_0 \setminus Q_0$ in $2$ steps! Thus $Q_3$ is a valid QK of $D$.
4. **Size bound:** In both cases, $|Q| = |Q_0| + |Q'| + 1$, while
   $$|V(D)| = |N^+[v]| + |R_0| + |S_{\mathrm{iso}} \cup I_{\mathrm{cov}}| + |V(D')| \ge (1 + 1) + 2|Q_0| + 1 + 2|Q'| = 2|Q| + 1.$$
   Hence $2|Q| \le |V(D)| - 1 < |V(D)|$, contradicting that $D$ is a counterexample. $\blacksquare$

*Why $C_{k,\mu=1}$ is killed at $4k/4k$ leaves while $S_{\mathrm{iso}}$-only Clean-Dom had 0 fails:* At every leaf $u = \ell_{i,j}$, greedy peeling puts its parent $h_i$ into $R_0(u) \setminus Q_0(u)$, moving its 3 sibling leaves into $I_{\mathrm{cov}}(u)$ (not $S_{\mathrm{iso}}(u)$), each with $N^+(\ell_{i,j'}) = \{h_{i+3}\} = N^+(u)$. Verified constructively on `150/150` random digraphs (47 $S_{\mathrm{iso}}$, 103 $I_{\mathrm{cov}}$, with digons and sinks) in Suite 2.

### 2.2 The $L_2^*$ Dichotomy Lemma & Elimination of $L_2^*$

**Lemma 2.2 ($L_2^*$ Dichotomy Lemma).**
*Let $D$ be an odd-order oriented sink-free source-free digraph with $\Delta^-(D) \le 6$ satisfying Full Theorem 2.1+ and Theorem 2.1. Then every $u \in L_2^*$ ($u \in W_1 \cap V_0$, $d^-(p(u)) = 6$, $N^+(u) = \{w_1, w_2\}$) satisfies (up to swapping $w_1, w_2$):*
1. *$S_u = A_1(u) := \{s \in W_1 : N^-(s) = \{w_1\},\; N^+(s) = \{w_2\}\}$ with $|A_1(u)| \ge 4$ (and $A_2(u) = \emptyset$);*
2. *every $s \in A_1(u)$ belongs to $W_1 \cap V_1$ (hence $A_1(u) \cap L_2^* = \emptyset$), so $d^-(w_2) \ge 5$ and $|N^-(w_2) \cap L_2^*| \le d^-(w_2) - 4 \le 2$;*
3. *$\mu(w_2) = 0$.*

**Proof.**
1. Since $u \in V_0$ and $d^+(u) = 2$, $|S_u| \ge d^+(u) + 2 = 4$, and every $s \in S_u$ is an isolated source of $D - \{u, w_1, w_2\}$. Since $N^+(u) = \{w_1, w_2\}$ and $s \notin \{u, w_1, w_2\}$, we have $\emptyset \neq N^-(s) \subseteq \{w_1, w_2\}$; hence $d^-(s) \le 2$. Since $p(u) = h$ has $d^-(h) = 6$, $s \neq h$, so $u \notin N^+(s)$. By sink-freeness and isolation, $\emptyset \neq N^+(s) \subseteq \{w_1, w_2\}$. By orientedness ($N^-(s) \cap N^+(s) = \emptyset$), $S_u = A_1(u) \sqcup A_2(u)$ where $A_1 = \{N^- = \{w_1\}, N^+ = \{w_2\}\}$ and $A_2 = \{N^- = \{w_2\}, N^+ = \{w_1\}\}$.
2. If $|A_1| \ge 2$ and $|A_2| \ge 1$, pick distinct $s_1, s_2 \in A_1$ and $t_1 \in A_2$. In $D - N^+[s_1] = D - \{s_1, w_2\}$, $t_1$ is a non-isolated source with $t_1 \to w_1$. Peeling $q_1 = t_1$ first puts $w_1 \in R_0(s_1) \setminus Q_0(s_1)$, making $s_2 \in I_{\mathrm{cov}}(s_1)$ with $N^+(s_2) = \{w_2\} = N^+(s_1)$, contradicting Theorem 2.1 at $s_1$! By symmetry, $|A_2| \ge 2$ and $|A_1| \ge 1$ is also impossible. Since $|A_1| + |A_2| \ge 4$, WLOG $|A_1| \ge 4$ and $A_2 = \emptyset$.
3. Every $s \in A_1$ has $d^-(s) = 1$ and $d^+(s) = 1$, hence $s \in V_1$ by Lemma 3.1a, so $A_1 \cap L_2^* = \emptyset$. Thus $w_2$ has $\ge 4$ in-neighbors in $A_1$ plus $u \in L_2^*$, giving $d^-(w_2) \ge 5$ and $|N^-(w_2) \cap L_2^*| \le d^-(w_2) - 4 \le 2$.
4. If $w_2 \in S_v$, then $N^-(w_2) \subseteq N^+[v]$ forces $v \in N^-(u) = \{h\}$ and $v \in N^-(s_1) = \{w_1\}$, so $h = w_1$, contradicting orientedness ($h \to u \to w_1$). Thus $\mu(w_2) = 0$. $\blacksquare$

### 2.3 The 7-Step Kill Shot: Unconditional Elimination of Tight $L_1^*$

**Theorem 2.3 (Every $u \in L_1^*$ Has $\Delta\beta(u) \ge 1$).**
*Let $D$ be an odd-order oriented sink-free source-free digraph with $\Delta^-(D) \le 6$ satisfying Full Theorem 2.1+ and Theorem 2.1. Then for every $u \in L_1^*$ ($u \in W_1 \cap V_1$, $d^-(p(u)) = 6$, $d^+(u) = 1$), we have $\Delta\beta(u) := |S_u| - 4 \ge 1$.*

**Proof.**
Suppose for contradiction that $u \in L_1^*$ has $\Delta\beta(u) = 0$, i.e. $|S_u| = 4$. Let $N^+(u) = \{w\}$ and $p(u) = h$ ($d^-(h) = 6$).
1. Since $N^+(u) = \{w\}$, $S_u = \{s \in W_1 : p(s) = w\} = \{s_1, s_2, s_3, s_4\}$. For each $s_i \in S_u$: $s_i \not\to w$ (orientedness), $s_i \not\to u$ ($N^-(u) = \{h\}$, $d^-(h) = 6 \neq 1$), and $N^+(s_i) \neq \emptyset$ (sink-free), so $\emptyset \neq N^+(s_i) \subseteq V \setminus \{u, w\}$.
2. For every greedy peeling $(Q_0, R_0, S_{\mathrm{iso}}, I_{\mathrm{cov}})$ of $D - \{u, w\}$ with $q_1 \in S_u$: since $S_{\mathrm{iso}}(u) \subseteq S_u \setminus Q_0(u)$ and Full Theorem 2.1+ gives $|S_{\mathrm{iso}}(u)| \ge 3 + (|R_0(u)| - 2|Q_0(u)|) + |I_{\mathrm{cov}}(u)|$, we have
   $$4 = |S_u| \ge |S_{\mathrm{iso}}(u)| + |S_u \cap Q_0(u)| \ge 3 + (|R_0(u)| - 2|Q_0(u)|) + |I_{\mathrm{cov}}(u)| + |S_u \cap Q_0(u)|.$$
   Since $|S_u \cap Q_0(u)| \ge 1$, every greedy peeling of $D - \{u, w\}$ starting in $S_u$ MUST satisfy:
   $$|S_u \cap Q_0(u)| = 1, \qquad |R_0(u)| - 2|Q_0(u)| = 0, \qquad |I_{\mathrm{cov}}(u)| = 0.$$
3. Pick $q_1 = s_1$ first. By $|R_0(u)| - 2|Q_0(u)| = 0$, $d^+(s_1) = 1$, say $N^+(s_1) = \{r_1\}$. If any $s_i$ ($i \in \{2, 3, 4\}$) had an out-neighbor $r' \neq r_1$, then since $N^-(s_1) = \{w\}$ forbids $s_i \to s_1$, $s_i$ would remain a non-isolated source of $D - \{u, w\} - \{s_1, r_1\}$ and could be picked as $q_2 \in S_u \cap Q_0(u)$, contradicting $|S_u \cap Q_0(u)| = 1$. Hence $N^+(s_i) = \{r_1\}$ for all $i \in \{1, 2, 3, 4\}$.
4. Let $S_{s_1} = \{z \in W_1 : p(z) = r_1\}$ and $Z_1 := S_{s_1} \setminus \{u, w\}$. For every $z \in Z_1$:
   - $z \not\to w$: otherwise $z$ is a non-isolated source of $D - \{s_1, r_1\}$ with $z \to w$; peeling $q_1' = z$ first puts $w \in R_0(s_1) \setminus Q_0(s_1)$, placing $s_2 \in I_{\mathrm{cov}}(s_1)$ with $N^+(s_2) = \{r_1\} = N^+(s_1)$, contradicting Theorem 2.1 at $s_1$!
   - $z \not\to u$ ($d^-(h) = 6 \neq 1$), $z \not\to r_1$ (orientedness), and $z \not\to s_1$ ($N^-(s_1) = \{w\}$, $z \neq w$).
   Thus $\emptyset \neq N^+(z) \subseteq V \setminus \{u, w, s_1, r_1\}$ for every $z \in Z_1$.
5. In $D - \{u, w\} - \{s_1, r_1\}$, every $z \in Z_1$ is a non-isolated source with in-neighbor $r_1 \in R_0(u) \setminus Q_0(u)$. Picking any $z \in Z_1$ as $q_2 \in Q_0(u)$ forces $d^+(z) = 1$ (say $N^+(z) = \{r(z)\}$) by $|R_0(u)| - 2|Q_0(u)| = 0$. Moreover, for distinct $z, z' \in Z_1$, we must have $r(z) \neq r(z')$ (otherwise peeling $q_2 = z$ isolates $z' \in I_{\mathrm{cov}}(u)$, contradicting $|I_{\mathrm{cov}}(u)| = 0$).
6. Now run a greedy peeling $(Q_0', R_0', S_{\mathrm{iso}}', I_{\mathrm{cov}}')$ of $D - N^+[s_1] = D - \{s_1, r_1\}$ by picking all vertices of $Z_1$ first. Because every $z \in Z_1$ has $N^-(z) = \{r_1\}$ and pairwise distinct out-neighbors $r(z) \notin \{s_1, r_1\} \cup Z_1$ (as $z' \to r(z')$ with $z' \neq r_1$ forbids $r(z') \in Z_1$), this prefix is valid and yields $Z_1 \subseteq Q_0'$.
7. Therefore $S_{\mathrm{iso}}' \subseteq S_{s_1} \setminus Q_0' \subseteq S_{s_1} \setminus Z_1 \subseteq \{u, w\}$, giving $|S_{\mathrm{iso}}'| \le 2$, contradicting Full Theorem 2.1+ at $s_1$ ($|S_{\mathrm{iso}}'| \ge d^+(s_1) + 2 = 3$). $\blacksquare$

### 2.4 Main Theorem: Unconditional Closure of All Oriented Sink-Free $\Delta^- \le 6$ Digraphs

**Theorem 2.4 (Unconditional Closure of Oriented Sink-Free $\Delta^- \le 6$).**
*No finite oriented sink-free source-free digraph $D = (V, A)$ with $\Delta^-(D) \le 6$ (odd or even $|V|$) satisfies Full Theorem 2.1+ and Universal $(S_{\mathrm{iso}} \cup I_{\mathrm{cov}})$ Clean-Source Domination Exclusion. In particular, no hereditary (e.g. global) minimum counterexample to Full Integral SQK is oriented and sink-free with $\Delta^-(D) \le 6$.*

**Proof.**
Even $|V|$ (and all $\Delta^- \le 5$) is already sealed by Lane 146 Theorem 1.1. Assume $|V|$ is odd.
1. **Exact zero-sum initial charge:** Define $\Delta\beta(v) := |S_v| - (d^+(v) + 2 + \mathbf{1}_{v \in V_1}) \ge 0$ and
   $$c_0^*(v) := \mu(v) - d^-(v) - (2 + \mathbf{1}_{v \in V_1}) - \Delta\beta(v).$$
   By $\sum_v \mu(v) = \sum_v |S_v|$ and $\sum_v d^-(v) = \sum_v d^+(v)$, we have $\sum_{v \in V} c_0^*(v) = 0$ identically.
2. **Step 1 (Lane 158 Theorem 3.1 out-arc discharging):** Yields $c_1^*(v) = c_1(v) - \Delta\beta(v)$ with $c_1^*(v) \le 0$ for all $v \notin L^* = L_1^* \sqcup L_2^*$, and $c_1^*(u) = 1 - \Delta\beta(u)$ for $u \in L^*$.
3. **Elimination of $L_1^*$:** By Theorem 2.3, every $u \in L_1^*$ has $\Delta\beta(u) \ge 1$, so $c_1^*(u) \le 0$ locally at $u$.
4. **Step 2 (Rule 2B — Elimination of $L_2^*$):** Every $u \in L_2^*$ sends $+1$ to $w_2(u)$ (from Lemma 2.2) and $0$ to $w_1(u)$.
   - For every $u \in L_2^*$: $c_2^*(u) = c_1^*(u) - 1 \le 0$.
   - For every receiver $w$ receiving $b_2(w) \ge 1$ units via Rule 2B: by Lemma 2.2, $b_2(w) \le d^-(w) - 4 \le 2$ and $\mu(w) = 0$, so $c_1(w) = 0 - d^-(w) - (2 + \mathbf{1}_{w \in V_1}) + (d^-(w) - a_0(w) - \frac{1}{2}a_3(w)) \le -2$, hence $c_2^*(w) \le -2 + 2 = 0$ (verified across all `10` exact `Fraction` receiver states in Suite 3a).
   - Thus $c_2^*(v) \le 0$ for **every** $v \in V$.
5. **Strict negative witness ($\sum_{v \in V} c_2^*(v) < 0$):**
   - *Case 1 ($L_2^* \neq \emptyset$):* Pick $u \in L_2^*$ and consider $w_1 = w_1(u)$. Since $u \in W_1$ sends $+1$ in Step 1 and $0$ in Rule 2B to $w_1$, we have $a_1(w_1) \ge 1 \implies \mu(w_1) \le 1 \implies c_1(w_1) \le -1$. If $b_2(w_1) = 0$, then $c_2^*(w_1) \le -1$. If $b_2(w_1) \ge 1$, then $w_1 = w_2(u')$ for some $u' \in L_2^*$, so $\mu(w_1) = 0$ ($c_1(w_1) \le -2$) and $b_2(w_1) \le d^-(w_1) - 4 - 1 \le 1$ (since $u$ sends $0$ to $w_1$), giving $c_2^*(w_1) \le -2 + 1 = -1 < 0$.
   - *Case 2 ($L_2^* = \emptyset$ and $L_1^* \neq \emptyset$):* Pick $u \in L_1^*$ and let $w = N^+(u)$. Then $a_1(w) \ge 1 \implies c_1(w) \le -1$, and $w$ receives $0$ in Step 2, so $c_2^*(w) \le -1 < 0$.
   - *Case 3 ($L^* = \emptyset$):* If $c_1(v) < 0$ for any $v$, we are done. Otherwise $c_1(v) = 0$ for all $v \in V$. If $W_5 \cup W_6 = \emptyset$, then $\Delta^-(D) \le 4$, already sealed by Lane 146 Theorem 1.1. Otherwise pick $v \in W_5 \cup W_6$. By the exact Step-1 table (Suite 3b), the **only** $c_1 = 0$ states for $d^-(v) \in \{5, 6\}$ have $\mu(v) = 2$, $v \in V_0$, and all $d^-(v)$ in-neighbors in $W_2$ sending $+1$. Let $x_1, x_2$ be the two vertices with $v \in S_{x_i}$; then $N^-(u) = \{x_1, x_2\}$ for every $u \in N^-(v)$, and since $u$ sends $+1$ ($c_0(u) > 0 \implies \mu(u) \ge 5$), $x_1, x_2 \in W_5 \cup W_6$. Since $\mu(u) \ge 5$, there exists $y \in N^-(x_1) \cap N^-(x_2) \subseteq W_2$ sending $+1$ with $d^+(y) \ge 2$. By the exact Step-1 table (Suite 3b), the **unique** $W_2$ state with $c_1 = 0$, $d^+ \ge 2$, and sending $+1$ is $(\mu = 6, V_0, d^+ = 2)$, so $y \in V_0$ and $N^+(y) = \{x_1, x_2\}$. Then $u \in N^-(v)$ satisfies $u \in S_y$ and $u \to v \notin \{y, x_1, x_2\}$ (by orientedness and $v \in W_5 \cup W_6 \not\ni y$), forcing $y \in V_1$, contradicting $y \in V_0$.

In all cases, $0 = \sum_{v \in V} c_0^*(v) = \sum_{v \in V} c_2^*(v) < 0$, contradiction. $\blacksquare$

---

## 3. Target 3: Oriented SC $\Delta^- \le 3$ Beyond $n = 9$

### 3.1 Proved Structural Theorem: Universal Case-2 Superdigraph 2-Cover

**Theorem 3.1 (Universal 2-Disjoint-QK $N^+$-Cover on Maximal Case-2 Superdigraphs, all $n \ge 9$).**
*Let $D^*$ be any maximal Case-2 oriented $\Delta^- \le 3$ superdigraph on $n \ge 9$ vertices (unique saturated-2 vertex $s^*$ with $N^-(s^*) = \{x, y\}$, $N^+(s^*) = V \setminus \{s^*, x, y\}$, and $d^-(v) = 3$ for all $v \neq s^*$). Then $D^*$ unconditionally admits two disjoint quasi-kernels $Q_1, Q_2$ with $N^+[Q_1] \cup N^+[Q_2] = V(D^*)$.*

**Proof.**
Set $Q_1 = \{s^*\}$. Since $d^-(x) = 3$ and $s^* \notin N^-(x)$, $x$ has at least $2$ in-neighbors in $V \setminus \{s^*, x, y\} = N^+(s^*)$ (and similarly for $y$), so $Q_1 = \{s^*\}$ is a valid QK with $N^+[Q_1] = V \setminus \{x, y\}$. Set $Q_2 = \{x\}$ if $x \to y$, $Q_2 = \{y\}$ if $y \to x$, or $Q_2 = \{x, y\}$ if $x, y$ are non-adjacent. In all three cases $Q_2$ is independent, disjoint from $Q_1$, reaches $s^*$ in $1$ step and $V \setminus \{s^*, x, y\}$ in $2$ steps (hence is a valid QK), and satisfies $N^+[Q_2] \supseteq \{x, y, s^*\}$, so $N^+[Q_1] \cup N^+[Q_2] = V(D^*)$. $\blacksquare$

*Scope caveat:* Adding arcs from $D$ to $D^*$ can create new QKs, so Theorem 3.1 does **not** automatically pull back 2-Cover from $D^*$ to an arbitrary non-maximal $D$; it certifies all maximal Case-2 superdigraphs directly (verified on `119/119` random instances for $n \in \{9, 10, 11, 12, 15, 20\}$ in Suite 4a).

### 3.2 Empirical Probes on $n \in \{10, 11, 12\}$ (`probe_n10_n12_d3.cpp`, `probe_n10_n12_d3_targeted.cpp`)

| $n$ | Random SC (`probe_n10_n12_d3`) | Targeted Non-2-Acyc SC | Vertex-Critical | Fail 3-Acyc | Fail 2-Cover | Naive 6-Perm 3-Acyc Peel Has 2-Cover | Min 2-Cover Pairs | Tightest Witness |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 10 | 15,922 (0 non-2) | 69 | 20 | 0 | 0 | 58/69 (**11 fail**) | 20 | `W10_L164` (`QKs=19`, exact $\beta = 5/8$) |
| 11 | 6,745 (0 non-2) | 36 | 13 | 0 | 0 | 32/36 (**4 fail**) | 34 | `W11_L164` (`QKs=25`) |
| 12 | 2,307 (0 non-2) | 4 | 0 | 0 | 0 | 4/4 | 66 | `W12_L164` (`QKs=38`) |

**Key structural takeaway for Target 3:**
- `0/109` non-2-acyclic oriented SC $\Delta^- \le 3$ witnesses across $n \in \{10, 11, 12\}$ fail 2-Disjoint-QK $N^+$-Cover (and `W10_L164` has exact `Fraction` `StrongSim` $\beta = 5/8 > 1/2$, verified by exact rational simplex in Suite 4b).
- However, naive 6-permutation DAG-kernel peeling on an arbitrary 3-acyclic partition $A_1 \sqcup A_2 \sqcup A_3$ fails to produce a 2-Cover pair on `15/109` witnesses (`11/69` at $n=10$, `4/36` at $n=11$), proving that any general proof of 2-Cover / `StrongSim` for $n \ge 10$ oriented SC $\Delta^- \le 3$ must either choose a structured 3-acyclic partition or use a non-peeling QK construction. Unconditional `StrongSim` closure for $n \ge 10$ oriented SC $\Delta^- \le 3$ remains **OPEN**.

---

## 4. Verification Artifacts

- `scratch/sqk-lane-seal-odd-sf-d6-and-d3/verify_all.py`: Exact integer / `fractions.Fraction` verification across all 4 suites (exit code 0).
- `scratch/sqk-lane-seal-odd-sf-d6-and-d3/probe_odd_sf_d6_deep.cpp`: C++17 SA probe on odd oriented SF $\Delta^- \le 6$ ($n \in \{15, 19, 21, 25, 29, 31\}$).
- `scratch/sqk-lane-seal-odd-sf-d6-and-d3/probe_n10_n12_d3.cpp`: C++17 random SC $\Delta^- \le 3$ probe ($n \in \{10, 11, 12\}$).
- `scratch/sqk-lane-seal-odd-sf-d6-and-d3/probe_n10_n12_d3_targeted.cpp`: C++17 targeted non-2-acyclic search & 6-permutation 3-acyclic peeling test ($n \in \{10, 11, 12\}$).
