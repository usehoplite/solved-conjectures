# SQK Lane 126: Airtight Theorem U++ at $\Delta^+(D) \le 6$ and Unconditional 1-Hop Discharging Proofs for Sink-Free $\Delta^-(D) \le 4$ (Arbitrary Digons) & Oriented $\Delta^-(D) \le 5$

## Executive Summary

1. **Target 2 — UNCONDITIONAL 15-LINE PROOFS (EXCEEDING TARGET):**
   - **Theorem A (All Sink-Free $\Delta^-(D) \le 4$, Arbitrary Digons):** Every finite loopless source-free sink-free digraph $D$ with $\Delta^-(D) \le 4$ (**arbitrary digons allowed**) has a vertex $v \in V(D)$ with $\Delta(v) := |S(v)| - d^+(v) \le +1$ (hence $\Delta(v) - |T(v)| \le +1$, satisfying Theorem U+).
   - **Theorem B (All Oriented Sink-Free $\Delta^-(D) \le 5$):** Every finite loopless **oriented** source-free sink-free digraph $D$ with $\Delta^-(D) \le 5$ has a vertex $v \in V(D)$ with $\Delta(v) - |T(v)| \le +1$ (satisfying Theorem U+).
   - **Sharpness at $\Delta^-(D) = 6$:** `SL-C_3[I_2]+4p` ($n = 30$, oriented strongly connected sink-free, $\Delta^-(D) = \Delta^+(D) = 6$) has $\min_{v \in V}(\Delta(v) - |T(v)|) = +2$ (`max_U+ = -1`), proving $\Delta^-(D) \le 5$ is the **exact sharp threshold** of Theorem U+ on oriented sink-free bounded-in-degree digraphs.
   - **Note on induction:** Because Theorem U+ can create sinks in $H^*$ and sink-bearing oriented $\Delta^-(D) \le 4$ refutes Theorem U+ (Lane 120: `C_3[I_2]+2p+2sinks`, $n = 30$), Theorems A & B unconditionally close the **one-step Theorem U+ existence problem** for all sink-free $\Delta^-(D) \le 4$ (digons) and oriented $\Delta^-(D) \le 5$, while full inductive SQK inside $\Delta^-(D) \le 4$ still requires a separate sink-elimination mechanism.
2. **Target 1 — Audit & Frontier of Theorem U++ at $\Delta^+(D) \le 6$:**
   - **Audit Catch & Fix (Theorem 1 — Airtight Theorem U++):** Auditing Lane 125's Theorem U++ uncovered a genuine edge case when $a_1(v) = 0$ and $v \notin N^+(Q')$: a subset $S_{\mathrm{rep}} \subseteq S(v)$ that 1-dominates $T(v)$ and 2-dominates $S(v)$ can fail to 2-dominate $N^+[v]$ (explicit 5-vertex witness verified in `verify_all.py`). Requiring $S_{\mathrm{rep}}$ to **also 2-dominate $N^+[v]$ whenever $a_1(v) = 0$** makes Theorem U++ 100% airtight (constructively verified on 300/300 random sink-free $\Delta^+ \le 6$ digraphs).
   - **Sink-Free $\Delta^+(D) \le 6$ Survival & Exact Sharpness at $\Delta^+(D) = 7$:** Airtight Theorem U++ survives **100% of structured families** — including ALL 11 uniform shifts, ALL 286 distinct triples of shifts, ALL 55 2-arc partner shifts, and 2,000 random partner routings of **`Cay(Z_12, {1, 3, 7}) + 3-partners`** ($n = 48$, `min max_U++ = 0`, `ArcU++ >= 8`), plus 11 Cayley bases, `SL-C_k[I_r]+qp` ($k=3,4,5$), and `SL-T_5[I_r]+qp` — AND **0 / 1,200,000 SA steps** (500k fresh + 300k seeded from tight `U++ = 0` seeds + 400k lexicographic SA from `C_4[I_3]+3p(prev-all)`). It is **tight at `0`** on `C_3[I_3]+3p(prev-all)` ($n = 36$, $\Delta^+ = 6$) and **sharply refuted at $\Delta^+(D) = 7$** by `C_3[I_3]+4p(prev-all)` ($n = 45$, oriented SC sink-free, `max_U++ = -2`, 0 nonneg vertices).
   - **Arbitrary-Sink $\Delta^+(D) \le 6$ & Multi-Sink Reductions:** Even 2 private sinks per hub refutes single-vertex `U++` (`Cay(Z_11, {1, 2, 3, 5}) + 2sinks`, $n = 33$, `max_U++ = -1`), and `Cay(Z_12, {1, 3, 7}) + 3sinks` ($n = 48$) refutes `U+`, `U++`, and `ArcU++` at `-2`. Both naive twin-sink deletion (`D - {z_1, z_2}`, fails when $h \notin N^+[Q']$) and hub+private-sink deletion (`D - {h, z_1, ..., z_q}`, fails when $h \in N^-(Q') \setminus N^+(Q')$) have exact lifting obstructions, so arbitrary-sink $\Delta^+(D) \le 6$ remains open.

---

## Part 1 — Audited Airtight Theorem U++ (Theorem 1)

Let $D = (V, A)$ be a finite loopless source-free digraph (arbitrary digons and sinks), $W = \{v \in V : d^+(v) \ge 1\}$. For $v \in W$, define:
- $N^+[v] = \{v\} \cup N^+(v)$,
- $S(v) = \{s \in V \setminus N^+[v] : N^-(s) \subseteq N^+[v]\}$ (independent set; every $s \in S(v)$ has $\emptyset \neq N^-(s) \subseteq N^+(v)$),
- $T(v) = N^+(S(v)) \setminus (N^+[v] \cup S(v))$,
- $U(v) = N^+[v] \sqcup S(v) \sqcup T(v)$, of size $|U(v)| = 1 + d^+(v) + |S(v)| + |T(v)|$,
- $a_1(v) = \mathbf{1}[v \notin N^+(S(v))] \in \{0, 1\}$.

Define $S_{\mathrm{rep}}(v) \subseteq S(v)$ to be a minimum-cardinality subset of $S(v)$ such that:
1. $S_{\mathrm{rep}}(v)$ 1-dominates $T(v)$;
2. $S_{\mathrm{rep}}(v)$ 2-dominates $S(v)$ (note: since $N^-(s_2) \subseteq N^+(v)$ for every $s_2 \in S(v)$, $s_1 \in S_{\mathrm{rep}}(v)$ 2-dominates $s_2 \in S(v) \setminus \{s_1\}$ iff $\exists x \in N^+(v)$ with $s_1 \to x \to s_2$);
3. **Airtightness Condition ($a_1(v) = 0$):** If $a_1(v) = 0$, $S_{\mathrm{rep}}(v)$ also 2-dominates $N^+[v]$. (Always feasible since $S(v)$ contains some $s^* \to v$, which 1-dominates $v$ and 2-dominates all of $N^+(v)$.)

**Audit counterexample to omitting Condition 3:** Let $V = \{0, 1, 2, 3, 4\}$ with arcs $0 \to 1, 0 \to 2, 1 \to 3, 1 \to 4, 3 \to 1, 4 \to 0, 2 \to 1$. At $v = 0$: $N^+[0] = \{0, 1, 2\}$, $S(0) = \{3, 4\}$, $T(0) = \emptyset$, $H_0 = \emptyset$ ($Q' = \emptyset$), and $a_1(0) = 0$ (since $4 \to 0$). Without Condition 3, $S_{\mathrm{rep}}^{\mathrm{naive}} = \{3\}$ 1-dominates $T(0) = \emptyset$ and 2-dominates $S(0) = \{3, 4\}$ (via $3 \to 1 \to 4$), yet $\{3\}$ fails to 2-dominate $0$ and $2$. Condition 3 forces $S_{\mathrm{rep}}(0) = \{3, 4\}$, which is a valid quasi-kernel of size $2 \le \lfloor 5/2 \rfloor$.

**Theorem 1 (Airtight Theorem U++).** *If $v \in W$ satisfies*
```math
\mathrm{margin}_{U++}(v) := 1 + d^+(v) + |S(v)| + |T(v)| - 2|S_{\mathrm{rep}}(v)| \ge 0,
```
*and the source-free remainder $H^*$ produced by Airtight CSC on $H_0 = D - U(v)$ (with partial QK $Q_{\mathrm{cur}}$) admits a quasi-kernel $Q^*$ of size $|Q^*| \le \lfloor |V(H^*)|/2 \rfloor$, then $Q' := Q_{\mathrm{cur}} \cup Q^*$ lifts to a valid quasi-kernel $Q = Q_0 \cup Q'$ of $D$ with $|Q| \le \lfloor |V(D)|/2 \rfloor$.*

*Proof.*
- **Branch 1 ($a_1(v) = 0$ or $v \in N^+(Q')$):** Set $Q_0 := S_{\mathrm{rep}}(v)$. Independence holds because $S(v)$ is independent, $Q'$ is independent, and there are no arcs between $S(v)$ and $H_0 \supseteq Q'$ in either direction ($N^-(S(v)) \subseteq N^+(v) \subseteq U(v)$ and $N^+(S(v)) \subseteq U(v)$). Every vertex of $H^*$ is 2-dominated by $Q^*$, every Rule-(ii) vertex of $H_0$ is 1-dominated by $Q_{\mathrm{cur}}$, and every Rule-(i) isolated source $w \in H_0$ is either 2-dominated by $Q_{\mathrm{cur}}$ or has an in-neighbor in $T(v)$ (since $w \in H_0$ implies $v \not\to w$, $S(v) \not\to w$, and $N^-_D(w) \not\subseteq N^+(v)$), hence is 2-dominated by $S_{\mathrm{rep}}(v)$ via Condition 1. $T(v)$ is 1-dominated and $S(v)$ is 2-dominated by $S_{\mathrm{rep}}(v)$ via Conditions 1–2. Finally, $N^+[v]$ is 2-dominated by $Q'$ if $v \in N^+(Q')$ and by $S_{\mathrm{rep}}(v)$ if $a_1(v) = 0$ (Condition 3). Size: $2|Q| = 2|S_{\mathrm{rep}}(v)| + 2|Q_{\mathrm{cur}}| + 2|Q^*| \le |U(v)| + (|V(H_0)| - |V(H^*)|) + |V(H^*)| = |V(D)|$.
- **Branch 2 ($a_1(v) = 1$ and $v \notin N^+(Q')$):** Identical to audited Theorem U+ ($Q_0 := \{v\} \cup S_{\mathrm{dom}}(v)$ with $|S_{\mathrm{dom}}(v)| \le \min(|T(v)|, |S(v)|)$ and margin $(d^+(v)-1) + \lvert |S(v)| - |T(v)| \rvert \ge 0$). $\blacksquare$

---

## Part 2 — Target 2: Unconditional 1-Hop Discharging Proofs for Sink-Free $\Delta^-(D) \le 4$ (Arbitrary Digons) & Oriented $\Delta^-(D) \le 5$

For any finite loopless source-free digraph $D = (V, A)$ and $x \in V$, let $A(x) := \{w \in V : x \in S(w)\}$.

**Lemma 1 (Universal In-Neighborhood Bound, Arbitrary Digons).** *For every $x \in V$ and every $u \in N^-(x)$, $A(x) \subseteq N^-(u)$. Consequently,*
```math
|A(x)| \le \min_{u \in N^-(x)} d^-(u) \le \Delta^-(D).
```
*Proof.* If $w \in A(x)$, then $x \in S(w)$, so $x \notin N^+[w]$ and $N^-(x) \subseteq N^+[w] = \{w\} \cup N^+(w)$. Since $u \in N^-(x)$, we have $u \neq w$ (otherwise $w = u \to x \implies x \in N^+(w)$, contradiction), so $u \in N^+(w)$, i.e., $w \in N^-(u)$. $\blacksquare$

### Theorem A (All Sink-Free $\Delta^-(D) \le 4$, Arbitrary Digons)

**Theorem A.** *Every finite loopless source-free sink-free digraph $D$ with $\Delta^-(D) \le 4$ (arbitrary digons allowed) has a vertex $v \in V(D)$ with $\Delta(v) := |S(v)| - d^+(v) \le +1$ (and hence $\Delta(v) - |T(v)| \le +1$, satisfying Theorem U+).*

*Proof.* Suppose for contradiction that $|S(v)| - d^+(v) \ge 2$ for every $v \in V$. Define the initial charge
```math
\Phi_0(w) := |A(w)| - d^-(w) - 2 \qquad (w \in V).
```
By double counting $\sum_w |A(w)| = \sum_v |S(v)|$ and $\sum_w d^-(w) = \sum_v d^+(v)$,
```math
\sum_{w \in V} \Phi_0(w) = \sum_{v \in V} \big(|S(v)| - d^+(v) - 2\big) \ge 0.
```
Let $V_k := \{w \in V : d^-(w) = k\}$. Apply a single 1-hop discharging rule: **each $v \in V_1$ sends $+1$ unit of charge along every outgoing arc $(v, x) \in A(D)$**, yielding
```math
\Phi_{\mathrm{final}}(w) := \Phi_0(w) - \mathbf{1}[w \in V_1] \cdot d^+(w) + |N^-(w) \cap V_1|,
```
with $\sum_{w \in V} \Phi_{\mathrm{final}}(w) = \sum_{w \in V} \Phi_0(w) \ge 0$. Evaluate $\Phi_{\mathrm{final}}(w)$ for every $w \in V$:
1. **If $N^-(w) \cap V_1 \neq \emptyset$:** By Lemma 1, $|A(w)| \le 1$, so $\Phi_0(w) \le 1 - d^-(w) - 2 = -d^-(w) - 1$. Since $|N^-(w) \cap V_1| \le d^-(w)$, we get $\Phi_{\mathrm{final}}(w) \le (-d^-(w) - 1) + d^-(w) = -1 \lt 0$.
2. **If $N^-(w) \cap V_1 = \emptyset$:** By Lemma 1, $|A(w)| \le 4$, and $w$ receives $0$.
   - If $w \in V_1$: since $D$ is sink-free, $d^+(w) \ge 1$, so $\Phi_{\mathrm{final}}(w) \le (4 - 1 - 2) - 1 = 0$.
   - If $w \in V_2$: $\Phi_{\mathrm{final}}(w) \le 4 - 2 - 2 = 0$.
   - If $w \in V_3 \cup V_4$: $\Phi_{\mathrm{final}}(w) \le 4 - d^-(w) - 2 \le -1 \lt 0$.

Thus $\Phi_{\mathrm{final}}(w) \le 0$ for every $w \in V$. Since $\sum_w \Phi_{\mathrm{final}}(w) \ge 0$, every vertex must satisfy $\Phi_{\mathrm{final}}(w) = 0$. In particular, no vertex lies in Case 1 (so $N^-(w) \cap V_1 = \emptyset$ for all $w \in V$, which forces $V_1 = \emptyset$ because $D$ is sink-free) and $V_3 = V_4 = \emptyset$. Hence $V = V_2$ ($d^-(w) = 2$ for all $w \in V$). By Lemma 1, $|A(w)| \le 2$ for all $w \in V$, giving $\Phi_{\mathrm{final}}(w) = \Phi_0(w) \le 2 - 2 - 2 = -2 \lt 0$, contradiction. $\blacksquare$

### Theorem B (All Oriented Sink-Free $\Delta^-(D) \le 5$, Sharp at $\Delta^-(D) = 6$)

**Lemma 2 (Oriented Leaf $T$-Forcing).** *In an oriented sink-free digraph $D$, if $v \in V$ has $d^+(v) = 1$, $d^-(v) \le 2$, and $|S(v)| - d^+(v) - |T(v)| \ge 2$, then $|T(v)| \ge 1$.*

*Proof.* Let $N^+(v) = \{y\}$. Every $s \in S(v)$ satisfies $N^-(s) = \{y\}$, hence $s \not\to y$ because $D$ is oriented. If $T(v) = \emptyset$, then $N^+(s) \subseteq N^+[v] \setminus \{y\} = \{v\}$ for every $s \in S(v)$, and since $D$ is sink-free each $s \in S(v)$ has $s \to v$. Thus $|S(v)| \le d^-(v) \le 2$, contradicting $|S(v)| \ge d^+(v) + |T(v)| + 2 = 3$. $\blacksquare$

**Theorem B.** *Every finite loopless oriented source-free sink-free digraph $D$ with $\Delta^-(D) \le 5$ has a vertex $v \in V(D)$ with $\Delta(v) - |T(v)| \le +1$ (satisfying Theorem U+). This is sharp at $\Delta^-(D) = 6$.*

*Proof.* Suppose for contradiction that $|S(v)| - d^+(v) - |T(v)| \ge 2$ for every $v \in V$. Set
```math
\Phi_0(w) := |A(w)| - d^-(w) - |T(w)| - 2,
```
so $\sum_{w \in V} \Phi_0(w) = \sum_{v \in V} (|S(v)| - d^+(v) - |T(v)| - 2) \ge 0$. Apply the 1-hop rule: **each $u \in V_1 \cup V_2$ sends $+1$ along every outgoing arc $(u, w) \in A(D)$**, so
```math
\Phi_{\mathrm{final}}(w) := \Phi_0(w) - \mathbf{1}[w \in V_1 \cup V_2] \cdot d^+(w) + |N^-(w) \cap (V_1 \cup V_2)|
```
with $\sum_w \Phi_{\mathrm{final}}(w) = \sum_w \Phi_0(w) \ge 0$. Evaluate $\Phi_{\mathrm{final}}(w)$ for every $w \in V$:
1. **If $N^-(w) \cap V_1 \neq \emptyset$:** By Lemma 1, $|A(w)| \le 1$, so $\Phi_0(w) \le -d^-(w) - 1$; receiving at most $d^-(w)$ gives $\Phi_{\mathrm{final}}(w) \le -1 \lt 0$.
2. **If $N^-(w) \cap V_1 = \emptyset$ and $N^-(w) \cap V_2 \neq \emptyset$:** By Lemma 1, $|A(w)| \le 2$, so $\Phi_0(w) \le -d^-(w)$; receiving at most $d^-(w)$ gives $\Phi_{\mathrm{final}}(w) \le 0$ (and $\le -1$ if $w \in V_1 \cup V_2$).
3. **If $N^-(w) \cap (V_1 \cup V_2) = \emptyset$:** By Lemma 1, $|A(w)| \le 5$, and $w$ receives $0$.
   - If $w \in V_4 \cup V_5$: $\Phi_{\mathrm{final}}(w) \le 5 - d^-(w) - 2 \le -1 \lt 0$.
   - If $w \in V_3$: $\Phi_{\mathrm{final}}(w) \le 5 - 3 - 2 = 0$.
   - If $w \in V_2$: either $d^+(w) \ge 2$ (giving $\Phi_{\mathrm{final}}(w) \le (5 - 2 - 2) - 2 = -1 \lt 0$) or $d^+(w) = 1$, in which case Lemma 2 gives $|T(w)| \ge 1$ and $\Phi_{\mathrm{final}}(w) \le (5 - 2 - 1 - 2) - 1 = -1 \lt 0$.
   - If $w \in V_1$: either $d^+(w) \ge 2$ (giving $\Phi_{\mathrm{final}}(w) \le (5 - 1 - 2) - 2 = 0$) or $d^+(w) = 1$, in which case Lemma 2 gives $|T(w)| \ge 1$ and $\Phi_{\mathrm{final}}(w) \le (5 - 1 - 1 - 2) - 1 = 0$.

Hence $\Phi_{\mathrm{final}}(w) \le 0$ for every $w \in V$. Equality $\Phi_{\mathrm{final}}(w) = 0$ everywhere forces $V_2 = \emptyset$ (every $w \in V_2$ has $\Phi_{\mathrm{final}}(w) \le -1$ in all three cases) and $V_1 = \emptyset$ (any $v \in V_1$ has an out-neighbor $w \in N^+(v)$ in Case 1 with $\Phi_{\mathrm{final}}(w) \le -1$). Then all vertices lie in Case 3, forcing $V_4 = V_5 = \emptyset$, so $V = V_3$; by Lemma 1, $|A(w)| \le 3$ for all $w$, giving $\Phi_{\mathrm{final}}(w) \le 3 - 3 - 2 = -2 \lt 0$, contradiction.

**Sharpness at $\Delta^-(D) = 6$:** `SL-C_3[I_2]+4p` ($n = 30$, oriented SC sink-free, $\Delta^-(D) = \Delta^+(D) = 6$) has $\min_{v \in V}(\Delta(v) - |T(v)|) = +2$ (`max_U+ = -1`). (For digon-bearing sink-free $\Delta^-(D) \le 5$, 120,000 SA steps found 0 violations, `min max_U+ = 4`.) $\blacksquare$

---

## Part 3 — Target 1: Sink-Free $\Delta^+(D) \le 6$ under Theorem U++, Sharpness at $\Delta^+(D) = 7$, and Multi-Sink Analysis

### 3.1 Structured Families & Deep Adversarial Search on Sink-Free $\Delta^+(D) \le 6$

All searches used the **100% airtight** Theorem U++ (enforcing Condition 3 when $a_1(v) = 0$):
- **`Cay(Z_12, {1, 3, 7}) + 3-partners` ($n = 48$, oriented SC sink-free, $\Delta^+(D) = 6$):**
  - All 11 uniform shifts (`sh = 1..11`) pass BOTH Theorem U+ (`min = 0`) and Theorem U++ (`min = 0` at shifts 5, 9, 11; `ArcU++ >= 8`).
  - All $\binom{13}{3} = 286$ distinct shift triples `(s1, s2, s3)`, all $\binom{11}{2} = 55$ 2-arc partner shifts `(s1, s2)` (`min U++ = 1`), and 2,000 randomized partner routings (`min U++ = 6`) pass Theorem U++.
  - *Why it passes:* Converting the 36 sinks into partners places them into $W$; any partner $p$ with $d^+(p) = 1$ pointing to hub $h'$ has $|S(p)| = 3$ and $|T(p)| \ge 1$, giving $\mathrm{margin}_{U+}(p) \ge 1 + 1 + 1 - 3 = 0$.
- **Other structured families ($\Delta^+(D) \le 6$):**
  - 11 Cayley bases (`Z_7..Z_16`) + 3-partners (all uniform shifts): 0 failures (`min U++ = 0`).
  - `SL-C_k[I_r] + qp` ($k \in \{3, 4, 5\}$, $r + q = 6$, all 3 partner modes): 0 failures (`min U++ = 0` on `pm = 1`).
  - `SL-T_5[I_r] + qp` ($r \in \{1, 2, 3\}$, $2r + q = 6$, all 3 partner modes): 0 failures (`min U++ = 3`).
  - **`C_3[I_3]+3p(prev-all)`** ($n = 36$, oriented SC sink-free, $\Delta^+(D) = 6$, partners of layer $i$ point to all 3 hubs of layer $i-1$): **exact tight witness** with `max_U++ = 0` (the 9 hubs hit `0`, the 27 partners hit `-2`).
- **1,200,000 SA steps on sink-free $\Delta^+(D) \le 6$ (oriented & digons):**
  - 500,000 fresh SA steps ($n = 12 \dots 48$, 250k oriented + 250k digons): 0 failures (`min U++ = 5`).
  - 300,000 seeded SA steps from 6 tight `U++ = 0` seeds (oriented & digons): 0 failures (`min U++ = 0`).
  - 400,000 lexicographic SA steps minimizing `(max_U++, cnt_nonneg, sum_pos)` starting from `C_4[I_3]+3p(prev-all)` ($n = 48$, only 12/48 nonneg vertices at `0`): 0 failures (`min U++ = 0`, `min cnt_nonneg = 12`).

### 3.2 Exact Sharpness of Theorem U++ at $\Delta^+(D) = 7$

**Proposition 1 (Sharpness of Theorem U++ at $\Delta^+(D) = 7$).** *The oriented strongly connected sink-free digraph `C_3[I_3]+4p(prev-all)` ($n = 45$, $\Delta^+(D) = 7$, where each hub $(i, a)$ has 3 hub out-neighbors in layer $i+1$ and 4 private partners, and each partner of $(i, a)$ sends arcs to all 3 hubs of layer $i-1$) refutes Theorem U++ at every vertex:*
- At every hub $v = (i, a)$: $d^+(v) = 7$, $|S(v)| = 12$, $|T(v)| = 2$, $S_{\mathrm{rep}}(v) = S(v)$ (size 12, since $N^+(S(v)) = V_i$ is disjoint from $N^+(v) = V_{i+1} \cup P_v$), giving $\mathrm{margin}_{U++}(v) = 1 + 7 + 12 + 2 - 24 = -2$.
- At every partner $p = (i, a, j)$: $d^+(p) = 3$, $|S(p)| = 12$, $|T(p)| = 3$, $S_{\mathrm{rep}}(p) = S(p)$ (size 12), giving $\mathrm{margin}_{U++}(p) = 1 + 3 + 12 + 3 - 24 = -5$.

Thus $\Delta^+(D) \le 6$ is the **exact conjectured threshold** of Theorem U++ on sink-free digraphs (0 / 1.2M+ SA failures at $\Delta^+ \le 6$; explicit oriented SC sink-free refutation at $\Delta^+ = 7$).

### 3.3 Arbitrary-Sink $\Delta^+(D) \le 6$ & Multi-Sink Reductions

- **2 private sinks per hub already refutes single-vertex `U++`:** `Cay(Z_11, {1, 2, 3, 5}) + 2sinks` ($n = 33$, $\Delta^+(D) = 6$) has `max_U+ = max_U++ = -1` (at every hub: $d^+ = 6$, $|S| = 8$, $|T| = 0$, $S_{\mathrm{rep}} = S$). And `Cay(Z_12, {1, 3, 7}) + 3sinks` ($n = 48$) refutes `U+`, `U++`, and `ArcU++` at `-2`.
- **Why naive multi-sink reductions do not immediately close arbitrary-sink $\Delta^+(D) \le 6$:**
  1. *Twin-sink deletion* ($H = D - \{z_1, z_2\}$ for private sinks $z_1, z_2$ of $h$): preserves source-freeness and $\Delta^+ \le 6$, but if the recursive QK $Q'$ of $H$ has $h \notin N^+[Q']$, lifting must add both $z_1$ and $z_2$ ($+2$ for $-2$ vertices, exceeding $\lfloor n/2 \rfloor$ by $+1$).
  2. *Hub+private-sink deletion* ($H = D - \{h, z_1, \dots, z_q\}$ when every non-sink out-neighbor of $h$ has $d^- \ge 2$): preserves source-freeness, but if $Q'$ has an arc $h \to q' \in Q'$ and no arc $Q' \to h$, $h$ cannot be added to $Q'$, forcing all $q$ sinks into $Q_0$ ($+q$ for $-(q+1)$ vertices, failing for $q \ge 2$).

---

## Artifacts & Verification

- `verify_all.py`: exact integer verification of all 3 suites (exit code `0`).
- `probe_d6_uplusplus.cpp`: structured families (`Cay(Z_12, {1, 3, 7}) + 3p`, 11 Cayley bases, `SL-C_k[I_r]+qp`) + 500k SA steps on sink-free $\Delta^+ \le 6$.
- `probe_d6_seeded_and_multisink.cpp`: `SL-T_5[I_r]+qp`, 2-arc partner shifts, and 300k seeded SA from tight `U++ = 0` seeds.
- `attack_d6_upp_hard.cpp`: $\Delta^+(D) = 7$ sharpness witnesses, digons $\Delta^-(D) \le 5$ SA (120k steps), and 400k lexicographic SA from `C_4[I_3]+3p(prev-all)`.
- `probe_din4_discharging.cpp` & `verify_din45_discharging.py`: Target 2 discharging probes and 10,000-graph verification.
