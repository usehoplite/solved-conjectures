# SQK Lane 195 — Independent Audit of Lane 190 & Unconditional Elimination of $M_{\mathrm{split}}$, Even-$n$ $d^+(v)=3$, and Odd-$n$ SF $d^+(v)=2$ ($\Delta^+ \le 6$)

**Scope:** Strictly inside `scratch/sqk-lane-audit-l190-and-unconditional-msplit-d6/`. Zero tracked repository or Lean files modified. All finite checks, witnesses, and tuple enumerations are verified with exact integer arithmetic in `verify_all.py` (6/6 suites PASS, exit 0).

---

## Executive Summary

1. **Target 1 — Independent Audit of Lane 190 (`thr_8bef46922d614c1f8419ab7874a03f97`):**
   - **Catch #0 in Unmodified Black-Box $R^{(2)}$ Lift (L185/L187):** **CONFIRMED.** Any $x \in M_{\mathrm{split}}(v, s_1)$ is a source of $R^{(2)}$ not in $S_{\mathrm{init}}(v)$ and not in $S_{\mathrm{init}}(s_1)$, and a naive black-box lift $S_{\mathrm{init}}(v) \cup Q_R$ from a QK $Q_R$ of the source-free core $R^{(2)} - M_{\mathrm{split}}(v, s_1)$ leaves every $x \in M_{\mathrm{split}}(v, s_1)$ at distance $\ge 3$. Verified by two explicit minimal 28-vertex even-$n$ oriented source-free sink-free $\Delta^+ = 6$ witnesses (both $s_1 \not\to v$ and $s_1 \to v$) satisfying Theorem 3.B at both $v$ and $s_1$ (Suite 1).
   - **No-$v$-in-$S_{\mathrm{init}}(s_1)$ Lemma & L190 Repaired Theorem 1.1+:** **CONFIRMED AIRTIGHT** (arbitrary digons, sinks, both parities $e \in \{0, 1\}$; Suite 2).
   - **Nuclear Leaf-Cascade Digon Edge-Case:** **CONFIRMED** ($L(w_j) \setminus \{v, s\} \subseteq S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v)$ on general digraphs; 3-vertex digon witness $v \leftrightarrow w \leftrightarrow s$ in Suite 6).
   - **Unconditional Theorem 2.A ($\delta^+(D) \ge 3$ for 100% of even-$n$ oriented $\Delta^+ \le 6$, zero sink-free assumption) & Odd-$n$ SF $\delta^+(D) \ge 2$:** **CONFIRMED AIRTIGHT** (Suite 3, Suite 5).

2. **Target 2 — Complete Unconditional Elimination of $M_{\mathrm{split}}$ & Full Closure of Even-$n$ $d^+=3$ and Odd-$n$ SF $d^+=2$ ($\Delta^+ \le 6$):**
   - **NEW Theorem 1.1++ (Unconditional $B_2$-Peeling Lift — Zero $M_{\mathrm{split}}$ Penalty):** By deleting $B_2 = A_v \cup A_{s_1} \cup U_{\mathrm{new}}$ (where $S' = S_{\mathrm{init}}(v) \setminus S_{\mathrm{init}}(s_1)$ and $U_{\mathrm{new}} = N^+(S') \setminus (A_v \cup A_{s_1})$), running Covered-Source Peeling on $R = D - B_2$ with seed $C_0 = \{s_1\} \cup S_{\mathrm{peel}}$ (minimal $S_{\mathrm{peel}} \subseteq S' \setminus \{s_1\}$ covering $U_{\mathrm{new}}$), every uncovered isolate $x \in I_{\mathrm{bad}}$ automatically lies in $U(s_1) \cap V(R)$ and cancels completely against Theorem 3.B at $s_1$, while Case 2 is killed in one line via $2|S_{\mathrm{peel}}| \le |S'| - 1 + |U_{\mathrm{new}}|$. This **completely annihilates Catch #0** and proves unconditionally (arbitrary digons, sinks, both parities $e \in \{0, 1\}$, **zero $M_{\mathrm{split}}$-free assumption**):
     $$|S_{\mathrm{init}}(v)| \ge 2 d^+(s_1) + 3 + 2e + \Delta_{\mathrm{free}}(v, s_1) + |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)| + |U_{\mathrm{new}}(v, s_1)| + |U(s_1) \cap B_2(v, s_1)|.$$
     Verified constructively across 2,500 random digraphs (digons, sinks, both parities, Case 1 & Case 2, 0 failures) and on both Catch #0 witnesses (Suite 1 & Suite 2).
   - **NEW Lemma ($U(v)$-Cap at $w_i$):** In any oriented source-free min-CE, $w_j \notin S_{\mathrm{init}}(w_i)$ for all $j \neq i$ (since $v \to w_j$ and $v \notin N^+[w_i]$). Hence $a_i + e_i = 0 \implies |S_{\mathrm{init}}(w_i)| \le 1 + |U(v)| \implies |U(v)| \ge d^+(w_i) + 1 + e$, and $a_i + e_i = 1$ (unique $z_i \in N^+(w_i) \setminus S_{\mathrm{init}}(v)$) $\implies |S_{\mathrm{init}}(w_i)| \le 1 + |U(v)| + d^+(z_i)$. Verified across 12,812 checks on 1,000 oriented digraphs (Suite 6).
   - **NEW Theorem 2.B (Unconditional $\delta^+(D) \ge 4$ for 100% of Even-$n$ Oriented $\Delta^+ \le 6$, Zero SF & Zero $M_{\mathrm{split}}$-Free Assumptions):** Combining Unconditional Theorem 1.1++ (with $|U_{\mathrm{new}}|$ and $|U(s) \cap B_2|$) and the $U(v)$-Cap kills **all 566/566** $(l_1, l_2, l_3, m_{\ge 2}, c_1, c_2, c_3)$ configurations at $d^+(v) = 3$ (566 $\to$ 10 tuples under Theorem 1.1++ $\to$ **0 survivors** with $U(v)$-Cap; Suite 4).
   - **NEW Theorem 2.C (Unconditional $\delta^+(D) \ge 3$ for 100% of Odd-$n$ Oriented Sink-Free $\Delta^+ \le 6$, Zero $M_{\mathrm{split}}$-Free Assumption):** Kills $d^+(v) = 1$ in 6 lines and kills **all 34/34** configurations at $d^+(v) = 2$ (34 $\to$ 4 configs under Theorem 1.1++ and $(a_i+e_i=0)$ $U(v)$-Cap $\to$ **0 survivors** with $(a_i+e_i=1)$ $U(v)$-Cap; Suite 5).

---

## 1. Preliminaries & Universal Covered-Source Peeling

Let $D = (V, A)$ be a finite loopless source-free digraph of order $n = |V|$ and parity $e = 1$ (if $n$ even) or $e = 0$ (if $n$ odd). If $D$ is an order-minimal counterexample to SQK (within any hereditary class closed under induced subdigraphs), then:
- Every independent QK $Q$ of $D$ satisfies $2|Q| \ge n + 1 + e$.
- Every proper induced source-free subdigraph $H \subsetneq D$ has an independent QK $Q_H$ with $2|Q_H| \le |V(H)|$.
- For any $u \in V$: $N^+[u] = \{u\} \cup N^+(u)$, $S_{\mathrm{init}}(u) = \{x \in V \setminus N^+[u] : \emptyset \neq N^-(x) \subseteq N^+[u]\}$ (which is an independent set, with $N^-(x) \subseteq N^+(u)$ for all $x \in S_{\mathrm{init}}(u)$), $A_u = N^+[u] \cup S_{\mathrm{init}}(u)$, and $U(u) = N^+(S_{\mathrm{init}}(u)) \setminus N^+[u]$ (disjoint from $N^+[u]$ and $S_{\mathrm{init}}(u)$).
- **Automatic sink-freeness on even $n$:** If $e = 1$ and $d^+(z) = 0$, then $D - z$ is source-free of odd order $n - 1$, so it has a QK $Q'$ with $|Q'| \le (n - 2)/2$; then $Q'$ (if $z$ is covered) or $Q' \cup \{z\}$ (otherwise) is a QK of $D$ of size $\le n/2$.

### Lemma 1.0 (Universal Covered-Source Peeling)
Let $D$ be an order-minimal counterexample, $B \subseteq V$ nonempty, $R = D - B$, and $C_0 \subseteq B$ an independent set with no arcs in either direction between $C_0$ and $V(R)$. Run the following loop starting from $Q_0 = \emptyset$, $W = V(R)$, $I_{\mathrm{bad}} = \emptyset$:
- While $R[W]$ has a source $x \in W$:
  1. If $d^+_{R[W]}(x) \ge 1$: set $Q_0 \leftarrow Q_0 \cup \{x\}$ and $W \leftarrow W \setminus N^+_{R[W]}[x]$.
  2. Else ($d^+_{R[W]}(x) = 0$, isolate of $R[W]$): if $x \in N^{++}(C_0 \cup Q_0)$, set $W \leftarrow W \setminus \{x\}$; otherwise set $Q_0 \leftarrow Q_0 \cup \{x\}$, $I_{\mathrm{bad}} \leftarrow I_{\mathrm{bad}} \cup \{x\}$, and $W \leftarrow W \setminus \{x\}$.

When the loop terminates, $R[W]$ is source-free (possibly empty). Let $Q^*$ be a QK of $R[W]$ with $2|Q^*| \le |W|$, and set $Q_R = Q_0 \cup Q^*$. Then:
1. $Q_R \cup C_0$ is independent in $D$ and covers all of $V(R)$ at distance $\le 2$.
2. $2|Q_R| \le |V(R)| + |I_{\mathrm{bad}}|$.
3. Every $x \in I_{\mathrm{bad}}$ is an **initial source of $R$** with $x \notin N^{++}(C_0)$.

**Proof.**
Every $z \in Q_0$ was a source of $R[W']$ when added (so no arcs from later vertices to $z$) and $N^+_{R[W']}[z]$ was deleted (so no arcs from $z$ to later vertices), so $Q_0$ is independent and has no arcs in either direction to the final $W$; since $C_0$ has no arcs to/from $V(R)$, $Q_R \cup C_0$ is independent. Coverage of $V(R)$ holds by construction. In the budget, each $z \in Q_0 \setminus I_{\mathrm{bad}}$ removes $\ge 2$ vertices for $+2$ in $2|Q_0|$, each covered isolate removes $1$ vertex for $0$, each $z \in I_{\mathrm{bad}}$ removes $1$ vertex for $+2$ (deficit $+1$), and $2|Q^*| \le |W|$, giving $2|Q_R| \le |V(R)| + |I_{\mathrm{bad}}|$. Finally, if $x \in I_{\mathrm{bad}}$ had an in-neighbor $y \in V(R) \setminus W$, then $y$ could not have been removed as an isolate (no out-neighbors in remaining $W'$), so $y \in N^+_{R[W']}(z)$ for some $z \in Q_0$ (as $y = z$ would have deleted $x$ with $z$), placing $x \in N^{++}(z) \subseteq N^{++}(Q_0)$, contradicting $x \in I_{\mathrm{bad}}$. $\blacksquare$

### Theorem 3.B (Universal $S_v$-Union Bound — Re-derived & Airtight)
For every order-minimal counterexample $D$ (arbitrary digons, sinks, parity $e \in \{0, 1\}$) and every $v \in V$ with $d^+(v) + e \ge 1$:
$$|S_{\mathrm{init}}(v)| - |U(v)| \ge d^+(v) + 2 + e.$$

**Proof.**
Choose an inclusion-minimal subset $S_{\mathrm{peel}} \subseteq S_{\mathrm{init}}(v)$ covering $U(v) = N^+(S_{\mathrm{init}}(v)) \setminus N^+[v]$. Then $|S_{\mathrm{peel}}| \le |U(v)|$ and $|S_{\mathrm{peel}}| \le |S_{\mathrm{init}}(v)|$. Set $B = N^+[v] \cup S_{\mathrm{init}}(v) \cup U(v)$, $R = D - B$, and $C_0 = S_{\mathrm{peel}}$. Every initial source $x$ of $R$ has $N^-(x) \subseteq B$, $N^-(x) \not\subseteq N^+[v]$ (since $x \notin S_{\mathrm{init}}(v)$), and $N^-(x) \cap S_{\mathrm{init}}(v) = \emptyset$ (since $x \notin U(v)$), so $N^-(x) \cap U(v) \neq \emptyset$, hence $x \in N^{++}(S_{\mathrm{peel}}) = N^{++}(C_0)$. By Lemma 1.0, $I_{\mathrm{bad}} = \emptyset$ and $2|Q_R| \le |V(R)| = n - d^+(v) - 1 - |S_{\mathrm{init}}(v)| - |U(v)|$.
- **Case 1:** $(S_{\mathrm{init}}(v) \cup Q_R) \cap N^-(v) \neq \emptyset$. Then $Q = S_{\mathrm{init}}(v) \cup Q_R$ is an independent QK of $D$ (covering $v$ at distance 1, $N^+(v)$ at distance 2, $S_{\mathrm{init}}(v)$ at distance 0, $U(v)$ at distance 1, and $V(R)$ via $S_{\mathrm{peel}} \cup Q_R$). Hence $n + 1 + e \le 2|Q| \le 2|S_{\mathrm{init}}(v)| + |V(R)| = n - d^+(v) - 1 + |S_{\mathrm{init}}(v)| - |U(v)|$, yielding $|S_{\mathrm{init}}(v)| - |U(v)| \ge d^+(v) + 2 + e$.
- **Case 2:** $(S_{\mathrm{init}}(v) \cup Q_R) \cap N^-(v) = \emptyset$. Then $Q = \{v\} \cup S_{\mathrm{peel}} \cup Q_R$ is an independent QK of $D$ with $2|Q| \le 2 + 2|S_{\mathrm{peel}}| + |V(R)| = n - d^+(v) + 1 + (2|S_{\mathrm{peel}}| - |S_{\mathrm{init}}(v)| - |U(v)|)$. Since $2|S_{\mathrm{peel}}| \le |S_{\mathrm{init}}(v)| + |U(v)|$, we get $2|Q| \le n - d^+(v) + 1 \le n + e - (d^+(v) + e - 1) \le n + e$ (and when $d^+(v) + e = 1$, $2|Q| \le n + 1 - d^+(v) = n$ if $e=0, d^+(v)=1$, or $2|Q| \le n + 1$ with $n$ even $\implies 2|Q| \le n$), contradicting $2|Q| \ge n + 1 + e$. $\blacksquare$

### Lemma 1.1 (No-$v$-in-$S_{\mathrm{init}}(s_1)$ Lemma — Confirmed Unconditional)
In any order-minimal counterexample $D$ (arbitrary digons, sinks, parity $e \in \{0, 1\}$), if $s_1 \in S_{\mathrm{init}}(v)$, then $v \notin S_{\mathrm{init}}(s_1)$.

**Proof.**
Since $s_1 \in S_{\mathrm{init}}(v)$, $N^+(v) \neq \emptyset$, so $d^+(v) + e \ge 1$. If $v \in S_{\mathrm{init}}(s_1)$, then $N^-(v) \subseteq N^+(s_1) \subseteq N^+[v] \cup U(v)$, which is disjoint from $S_{\mathrm{init}}(v) \cup V(R)$ in the proof of Theorem 3.B at $v$ (since $S_{\mathrm{init}}(v)$ is independent). This forces Case 2 of Theorem 3.B at $v$, which is impossible. $\blacksquare$

---

## 2. Target 1 — Independent Audit of Lane 190

### 2.1 Catch #0 in Unmodified Black-Box $R^{(2)}$ Lift (L185/L187) — CONFIRMED
For $v \in V$ and $s_1 \in S_{\mathrm{init}}(v)$, define $F = N^+(v) \setminus A_{s_1}$, $T = S_{\mathrm{init}}(s_1) \setminus N^+[v]$, $R^{(2)} = D - (A_v \cup A_{s_1})$, and
$$M_{\mathrm{split}}(v, s_1) = \{x \in R^{(2)} : N^-(x) \subseteq F \cup T,\; N^-(x) \cap F \neq \emptyset,\; N^-(x) \cap T \neq \emptyset\}.$$
Every $x \in M_{\mathrm{split}}(v, s_1)$ has:
- $N^-(x) \subseteq F \cup T \subseteq A_v \cup A_{s_1}$, so $x$ is an initial source of $R^{(2)}$.
- $N^-(x) \cap T \neq \emptyset$ with $T \cap N^+[v] = \emptyset$, so $x \notin S_{\mathrm{init}}(v)$.
- $N^-(x) \cap F \neq \emptyset$ with $F \cap N^+[s_1] = \emptyset$, so $x \notin S_{\mathrm{init}}(s_1)$.
- In a naive black-box lift $Q_{\mathrm{naive}} = S_{\mathrm{init}}(v) \cup Q_R$ from a QK $Q_R$ of the source-free core $R^{(2)} - M_{\mathrm{split}}(v, s_1)$ where $Q_R \cap N^-(v) \neq \emptyset$ (Case 2), $F \subseteq N^+(v)$ is at distance $2$ from $Q_R$ and $T \subseteq S_{\mathrm{init}}(s_1)$ is at distance $2$ from $s_1$, so every $x \in M_{\mathrm{split}}(v, s_1)$ lies at distance $\ge 3$ from $Q_{\mathrm{naive}}$.

**Exact Minimal Witnesses (Suite 1):** Two explicit 28-vertex even-$n$ oriented source-free sink-free $\Delta^+ = 6$ digraphs (both $s_1 \not\to v$ and $s_1 \to v$) satisfy Theorem 3.B at both $v$ and $s_1$:
- **$s_1 \not\to v$ ($n=28$, $\Delta^+=6$):** $d^+(v)=2$, $|S_{\mathrm{init}}(v)|=7$, $|U(v)|=2$ ($7-2=5 \ge 5$); $d^+(s_1)=2$, $|S_{\mathrm{init}}(s_1)|=9$, $|U(s_1)|=3$ ($9-3=6 \ge 5$); $\Delta_{\mathrm{free}}=3$, unmodified Theorem 1.1+ RHS $= 12 > 7$; $|M_{\mathrm{split}}|=3$; naive lift $S_{\mathrm{init}}(v) \cup Q_K$ leaves the exact 3 vertices of $M_{\mathrm{split}}$ uncovered; our new $B_2$-Peeling Lift produces a valid independent QK of size $12 \le 14$.
- **$s_1 \to v$ ($n=28$, $\Delta^+=6$):** $d^+(v)=2$, $|S_{\mathrm{init}}(v)|=7$, $|U(v)|=2$ ($7-2=5 \ge 5$); $d^+(s_1)=3$, $|S_{\mathrm{init}}(s_1)|=10$, $|U(s_1)|=3$ ($10-3=7 \ge 6$); $\Delta_{\mathrm{free}}=2$, unmodified Theorem 1.1+ RHS $= 13 > 7$; $|M_{\mathrm{split}}|=3$; naive lift leaves exact $M_{\mathrm{split}}$ uncovered; our new $B_2$-Peeling Lift produces a valid independent QK of size $11 \le 14$.

### 2.2 Audit Verdicts on Remaining Lane 190 Claims
- **L190 Repaired Theorem 1.1+:** **CONFIRMED** (and strictly superseded by our Unconditional Theorem 1.1++ below, which eliminates the $+|Z_{\mathrm{uncov}} \cap M_{\mathrm{split}}(v, s_1)|$ term completely).
- **L187/L190 Nuclear Leaf-Cascade Digon Edge-Case:** **CONFIRMED.** On general digraphs, $L(w_j) \setminus \{v, s\} \subseteq S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v)$ (3-vertex digon witness $v \leftrightarrow w \leftrightarrow s$ has $v \in L(w) \setminus S_{\mathrm{init}}(v)$, Suite 6); on oriented digraphs, $v, s \notin L(w_j)$ automatically.
- **L190 Unconditional Theorem 2.A ($\delta^+(D) \ge 3$ for even-$n$ oriented $\Delta^+ \le 6$, zero SF) & Odd-$n$ SF $\delta^+(D) \ge 2$:** **CONFIRMED AIRTIGHT** (Suite 3 & Suite 5).

---

## 3. Target 2 — Unconditional Elimination of $M_{\mathrm{split}}$ (Theorem 1.1++)

### Theorem 1.1++ (Unconditional $B_2$-Peeling Lift — Zero $M_{\mathrm{split}}$ Penalty)
Let $D = (V, A)$ be an order-minimal counterexample to SQK (arbitrary digons, sinks, parity $e \in \{0, 1\}$), let $v \in V$, and let $s_1 \in S_{\mathrm{init}}(v)$ with $d^+(s_1) + e \ge 1$. Define:
- $A_v = N^+[v] \cup S_{\mathrm{init}}(v)$, $A_{s_1} = N^+[s_1] \cup S_{\mathrm{init}}(s_1)$,
- $S' = S_{\mathrm{init}}(v) \setminus S_{\mathrm{init}}(s_1)$ (note $s_1 \in S'$),
- $U_{\mathrm{new}}(v, s_1) = N^+(S') \setminus (A_v \cup A_{s_1})$,
- $B_2(v, s_1) = (A_v \cup A_{s_1}) \sqcup U_{\mathrm{new}}(v, s_1)$,
- $\Delta_{\mathrm{free}}(v, s_1) = |N^+[v] \setminus A_{s_1}|$.

Then:
$$|S_{\mathrm{init}}(v)| \ge 2 d^+(s_1) + 3 + 2e + \Delta_{\mathrm{free}}(v, s_1) + |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)| + |U_{\mathrm{new}}(v, s_1)| + |U(s_1) \cap B_2(v, s_1)|.$$

**Proof.**
1. **Exact size of $A_v \cup A_{s_1}$:** By Lemma 1.1, $v \notin S_{\mathrm{init}}(s_1)$. Since $s_1 \in S_{\mathrm{init}}(v)$ and $S_{\mathrm{init}}(v)$ is independent, $S_{\mathrm{init}}(v) \cap N^+[s_1] = \{s_1\}$. Partitioning $A_v \cap A_{s_1}$ gives:
   $$|A_v \cap A_{s_1}| = |N^+[v] \cap A_{s_1}| + 1 + |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)| = (d^+(v) + 1 - \Delta_{\mathrm{free}}(v, s_1)) + 1 + |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|.$$
   Therefore:
   $$|A_v \cup A_{s_1}| = d^+(s_1) + |S_{\mathrm{init}}(v)| + |S_{\mathrm{init}}(s_1)| + \Delta_{\mathrm{free}}(v, s_1) - |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|.$$
2. **Minimal $S_{\mathrm{peel}}$ & Covered-Source Peeling on $R = D - B_2(v, s_1)$:** Since $N^+(s_1) \subseteq A_{s_1}$ is disjoint from $U_{\mathrm{new}}$, we have $U_{\mathrm{new}} \subseteq N^+(S' \setminus \{s_1\})$. Choose an inclusion-minimal $S_{\mathrm{peel}} \subseteq S' \setminus \{s_1\}$ covering $U_{\mathrm{new}}$; then $|S_{\mathrm{peel}}| \le |U_{\mathrm{new}}|$ and $|S_{\mathrm{peel}}| \le |S'| - 1$, so $2|S_{\mathrm{peel}}| \le |S'| - 1 + |U_{\mathrm{new}}|$.
   Set $C_0 = \{s_1\} \cup S_{\mathrm{peel}} \subseteq S'$. Because $N^-(S') \subseteq N^+(v) \subseteq B_2$ and $N^+(S') \subseteq B_2$, there are no arcs in either direction between $S'$ and $V(R)$. Run Lemma 1.0 on $R = D - B_2$ with seed $C_0$, yielding $Q_R = Q_0 \cup Q^*$ and $I_{\mathrm{bad}} \subseteq V(R)$ with $2|Q_R| \le |V(R)| + |I_{\mathrm{bad}}|$.
3. **Proof that $I_{\mathrm{bad}} \subseteq U(s_1) \cap V(R)$:** Let $x \in I_{\mathrm{bad}}$. By Lemma 1.0(3), $x$ is an initial source of $R$ ($N^-(x) \subseteq B_2$) and $x \notin N^{++}(C_0)$.
   - $N^-(x) \cap S' = \emptyset$ (since $x \notin N^+(S') \subseteq B_2$).
   - $N^-(x) \cap U_{\mathrm{new}} = \emptyset$ (since $U_{\mathrm{new}} \subseteq N^+(S_{\mathrm{peel}}) \subseteq N^+(C_0)$, so an in-neighbor in $U_{\mathrm{new}}$ would place $x \in N^{++}(C_0)$).
   - $N^-(x) \cap N^+[s_1] = \emptyset$ (since $s_1 \in C_0$: $s_1 \not\to x$ as $x \notin A_{s_1}$, and $N^+(s_1) \cap N^-(x) = \emptyset$ as $x \notin N^{++}(s_1)$).
   - Since $S_{\mathrm{init}}(v) \setminus S' \subseteq S_{\mathrm{init}}(s_1)$, this leaves $N^-(x) \subseteq N^+[v] \cup S_{\mathrm{init}}(s_1)$.
   - Because $D$ is source-free and $x \notin N^+[v] \cup S_{\mathrm{init}}(v)$, we have $N^-(x) \not\subseteq N^+[v]$, hence $N^-(x) \cap S_{\mathrm{init}}(s_1) \neq \emptyset$. Since $x \notin N^+[s_1]$, $x \in U(s_1) \cap V(R)$!
   Therefore $|U(s_1)| - |I_{\mathrm{bad}}| \ge |U(s_1) \cap B_2(v, s_1)| \ge 0$.
4. **Case Split on $(S' \cup Q_R) \cap N^-(v)$:**
   - **Case 1: $(S' \cup Q_R) \cap N^-(v) \neq \emptyset$.** Set $Q = S' \cup Q_R$. Then $Q$ is independent and covers $v$ (dist 1), $N^+(v)$ (dist 2 via $v$), $S'$ (dist 0), $N^+(S') \supseteq N^+(s_1) \cup U_{\mathrm{new}}$ (dist 1), $S_{\mathrm{init}}(s_1) \supseteq S_{\mathrm{init}}(v) \cap S_{\mathrm{init}}(s_1)$ (dist 2 via $s_1 \in S'$), and $V(R)$ (via $C_0 \cup Q_R \subseteq Q$). Using $|V(R)| = n - |A_v \cup A_{s_1}| - |U_{\mathrm{new}}|$ and Theorem 3.B at $s_1$ ($|S_{\mathrm{init}}(s_1)| \ge d^+(s_1) + 2 + e + |U(s_1)|$):
     $$n + 1 + e \le 2|Q| \le 2|S'| + |V(R)| + |I_{\mathrm{bad}}|$$
     $$\le n - 2 d^+(s_1) - 2 - e + |S_{\mathrm{init}}(v)| - |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)| - \Delta_{\mathrm{free}}(v, s_1) - |U_{\mathrm{new}}| - (|U(s_1)| - |I_{\mathrm{bad}}|).$$
     Rearranging gives the exact claimed inequality!
   - **Case 2: $(S' \cup Q_R) \cap N^-(v) = \emptyset$.** Set $Q = \{v\} \cup C_0 \cup Q_R = \{v, s_1\} \cup S_{\mathrm{peel}} \cup Q_R$. Then $Q$ is independent ($v \not\to C_0 \cup Q_R$ as $C_0 \cup Q_R \cap N^+[v] = \emptyset$, and $C_0 \cup Q_R \not\to v$ by Case 2) and covers $N^+[v] \cup S_{\mathrm{init}}(v)$ (via $v$), $N^+[s_1] \cup S_{\mathrm{init}}(s_1)$ (via $s_1$), $U_{\mathrm{new}}$ (via $S_{\mathrm{peel}}$), and $V(R)$ (via $C_0 \cup Q_R$). Its size satisfies:
     $$2|Q| = 4 + 2|S_{\mathrm{peel}}| + 2|Q_R| \le n + 2 - 2 d^+(s_1) - e - \Delta_{\mathrm{free}}(v, s_1) + (2|S_{\mathrm{peel}}| - |S'| - |U_{\mathrm{new}}|) - (|U(s_1)| - |I_{\mathrm{bad}}|).$$
     Since $2|S_{\mathrm{peel}}| - |S'| - |U_{\mathrm{new}}| \le -1$, $|U(s_1)| - |I_{\mathrm{bad}}| \ge 0$, $\Delta_{\mathrm{free}}(v, s_1) \ge 1$ (as $s_1 \in S' \implies s_1 \not\to v \implies v \in N^+[v] \setminus A_{s_1}$), and $2 d^+(s_1) + e \ge 1$ (as $d^+(s_1) + e \ge 1$), we obtain:
     $$2|Q| \le n + 1 - 1 - 1 = n - 1 < n + 1 + e,$$
     a contradiction. Thus Case 2 is impossible! $\blacksquare$

### Corollary 1.2 (Disjoint Branch Contributions & Exact $|U_{\mathrm{new}}|$ Lower Bound)
Let $D$ be an oriented source-free min-CE, $v \in V$ with $N^+(v) = \{w_1, \dots, w_d\}$, $L(w_i) = \{s \in S_{\mathrm{init}}(v) : N^-(s) = \{w_i\}\}$, $\ell_i = |L(w_i)|$, and $U_i = N^+(L(w_i)) \setminus N^+[v] \subseteq U(v)$. For any $s \in L(w_i)$, let $h_v = \mathbf{1}_{s \to v}$, $H = \{j \neq i : s \to w_j\}$, and $k_u = |N^+(s) \cap U(v)| = d^+(s) - h_v - |H|$. Then:
1. **Branch $w_i$:** Contributes $\ge 1$ if $h_v = 0$ (since $w_i \notin A_s$), and $\ge \min(1, \ell_i - 1)$ if $h_v = 1$ (either $w_i \notin S_{\mathrm{init}}(s)$ giving $+1$ to $\Delta_{\mathrm{free}}$, or $w_i \in S_{\mathrm{init}}(s)$ giving $L(w_i) \setminus \{s\} \subseteq U(s) \cap B_2(v, s)$ of size $\ell_i - 1$).
2. **Each branch $w_j$ ($j \neq i$):** If $j \in H$, contributes $+\ell_j$ to $|S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v)|$ (Nuclear Leaf-Cascade). If $j \notin H$, contributes $+1$ if $h_v = 0$, and $\ge \min(1, \ell_j)$ if $h_v = 1$ (either $w_j \notin S_{\mathrm{init}}(s)$ giving $+1$ to $\Delta_{\mathrm{free}}$, or $w_j \in S_{\mathrm{init}}(s)$ giving $L(w_j) \subseteq U(s) \cap B_2(v, s)$ of size $\ell_j$).
3. **$U_{\mathrm{new}}(v, s)$:** Because $L(w_i) \subseteq S'$ and no vertex of $U(v) \setminus N^+(s)$ hit by $S' \setminus \{s\}$ can lie in $S_{\mathrm{init}}(s)$ (its in-neighbor in $S' \setminus \{s\}$ is outside $N^+[s]$), we have $|U_{\mathrm{new}}(v, s)| \ge |U_i| - k_u$; moreover, if $H = \emptyset$, then $S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v) = \emptyset$, so $S' = S_{\mathrm{init}}(v)$ and $|U_{\mathrm{new}}(v, s)| = |U(v)| - k_u$.

### Lemma 1.3 (The $U(v)$-Cap at $w_i$)
Let $D$ be an oriented source-free min-CE of parity $e \in \{0, 1\}$, $v \in V$, and $w_i \in N^+(v)$ with $d^+(w_i) = \ell_i + c_i + a_i + e_i$ (where $a_i = |N^+(w_i) \cap N^+(v)|$ and $e_i = |N^+(w_i) \setminus A_v|$). Then:
1. For every $w_j \in N^+(v) \setminus \{w_i\}$, $w_j \notin S_{\mathrm{init}}(w_i)$ (since $v \to w_j$ and $v \notin N^+[w_i]$ by orientation).
2. If $a_i + e_i = 0$ (i.e., $N^+(w_i) \subseteq S_{\mathrm{init}}(v)$), then $S_{\mathrm{init}}(w_i) \subseteq \{v\} \cup U(v)$, so $|S_{\mathrm{init}}(w_i)| \le 1 + |U(v)|$; combined with Theorem 3.B at $w_i$,
   $$|U(v)| \ge d^+(w_i) + 1 + e.$$
3. If $a_i + e_i = 1$ with unique $z_i \in N^+(w_i) \setminus S_{\mathrm{init}}(v)$, then $S_{\mathrm{init}}(w_i) \subseteq \{v\} \cup U(v) \cup N^+(z_i)$, so $|S_{\mathrm{init}}(w_i)| \le 1 + |U(v)| + d^+(z_i)$.

---

## 4. New Unconditional Minimum Out-Degree Theorems for $\Delta^+ \le 6$

### Theorem 2.B (Unconditional $\delta^+(D) \ge 4$ for Even-$n$ Oriented $\Delta^+ \le 6$, Zero SF Assumption)
Every even-order oriented source-free order-minimal counterexample $D$ to SQK with $\Delta^+(D) \le 6$ satisfies $\delta^+(D) \ge 4$.

**Proof (verified exhaustively in Suites 3 & 4).**
- $D$ is automatically sink-free ($\delta^+(D) \ge 1$) and satisfies No Dominated Twins ($N^-(x) = N^-(y) \wedge N^+(x) \subseteq N^+(y)$ is impossible on even $n$), so $\{N^+(s) : s \in L(w_i)\}$ is a Sperner antichain.
- $d^+(v) = 1$ and $d^+(v) = 2$ are killed unconditionally (Suite 3: Sperner kills $\ell \in \{4 \dots 7\}$ at $d^+=1$; all 13 configs at $d^+=2$ have 0 survivors), giving $\delta^+(D) \ge 3$.
- Suppose $d^+(v) = 3$ with $N^+(v) = \{w_1, w_2, w_3\}$, $\ell_1 \ge \ell_2 \ge \ell_3$, $S = \ell_1 + \ell_2 + \ell_3 + m_{\ge 2} \in [11, 18]$, and $c_1 + c_2 + c_3 \ge 2 m_{\ge 2}$ with $\ell_i + c_i \le 6$.
- Applying Unconditional Theorem 1.1++ (Corollary 1.2) + Sperner antichain counts on each $L(w_i)$ eliminates **556 of 566** $(l_1, l_2, l_3, m_{\ge 2}, c_1, c_2, c_3)$ configurations, leaving only 10 tuples:
  `(15,4,4,4,3)`, `(16,5,5,4,2)`, `(16,5,5,5,1)`, `(16,6,4,4,2)`, `(16,6,5,4,1)`, `(16,6,5,5,0)`, `(16,6,6,4,0)`, `(17,6,5,5,1)`, `(17,6,6,5,0)`, `(18,6,6,6,0)`.
- Every single one of these 10 tuples forces $\ell_i + c_i = 6$ for at least one $i \in \{1, 2, 3\}$ (for `(15,4,4,4,3)`: $c_1=c_2=c_3=2$; for `(16,5,5,4,2)`: $c_1=c_2=1$; for `(16,5,5,5,1)`: at least two $c_i=1$; for the other 7: $\ell_1 = 6$).
- By Lemma 1.3(2) ($e = 1$, $d^+(w_i) = 6$, $a_i + e_i = 0$), this forces $|U(v)| \ge 6 + 2 = 8$.
- Yet in all 10 tuples, Theorem 1.1++ forces $H = \emptyset$ (hitting any $w_j$ adds $\ell_j \ge 4$) and hence $|U_{\mathrm{new}}(v, s)| = |U(v)| - k_u$, which bounds $|U(v)| \le 6 < 8$ (exact max $|U(v)| \in \{3, 4, 5, 6\}$). Exhaustive check over all 566 configs yields **0 survivors** (Suite 4). $\blacksquare$

### Theorem 2.C (Unconditional $\delta^+(D) \ge 3$ for Odd-$n$ Oriented Sink-Free $\Delta^+ \le 6$)
Every odd-order oriented source-free sink-free order-minimal counterexample $D$ to SQK with $\Delta^+(D) \le 6$ satisfies $\delta^+(D) \ge 3$.

**Proof (verified exhaustively in Suite 5).**
- **$d^+(v) = 1$ ($N^+(v) = \{w\}$):** $S = \ell(w) \in [3, 6]$ by Theorem 3.B at $v$. By Theorem 1.1++ at any $s \in L(w)$ ($e = 0$, $d^+(s) \ge 1$), $w$ contributes $\ge \min(1, \ell(w)-1) = 1$, so $S \ge 2 d^+(s) + 4 + \mathbf{1}_{s \not\to v}$. Since $S \le 6$, every $s \in L(w)$ has $d^+(s) = 1$ and $N^+(s) = \{v\}$. Then $S_{\mathrm{init}}(s) \subseteq N^+(v) = \{w\}$, so $|S_{\mathrm{init}}(s)| \le 1 < 3 = d^+(s) + 2$, contradicting Theorem 3.B at $s$. Thus $\delta^+(D) \ge 2$.
- **$d^+(v) = 2$ ($N^+(v) = \{w_1, w_2\}$, $\ell_1 \ge \ell_2$):** Applying Unconditional Theorem 1.1++ (Corollary 1.2) and Lemma 1.3(2) ($\ell_i + c_i = 6 \implies |U(v)| \ge 7$) eliminates **30 of 34** configurations, leaving only 4 `(S, l1, l2, m2, c1, c2, U)` survivors:
  `(9, 4, 4, 1, 1, 1, 1)`, `(9, 5, 4, 0, 0, 0, 1)`, `(10, 5, 5, 0, 0, 0, 1)`, `(10, 5, 5, 0, 0, 0, 2)`.
- In all 4 survivors, $\ell_1 + c_1 = 5$ (and $\ell_2 + c_2 = 5$ in 3 of them). If $d^+(w_1) = 5$, then $a_1 + e_1 = 0 \implies |U(v)| \ge 6 > 2$ (Lemma 1.3(2)), impossible. Hence $d^+(w_1) = 6$ and $a_1 + e_1 = 1$ (unique $z_1 \in N^+(w_1) \setminus S_{\mathrm{init}}(v)$), and similarly for $w_2$ when $\ell_2 + c_2 = 5$. Moreover, in all 4 survivors $\min(\ell_1, \ell_2) \ge 4$, so by Theorem 1.1++ no $s \in L(w_i)$ can hit $w_j$ ($2(2)+3+1+4=12>10$), and every $s \in L(w_i)$ has $d^+(s) = 2$ and $N^+(s) \subseteq \{v\} \cup U(v)$, hence hits $\ge 1$ vertex of $U(v)$.
  - **Case A ($\ell_2 + c_2 = 5$, survivors 1, 3, 4):** By orientation, some $i \in \{1, 2\}$ has $z_i \neq w_j$ ($j = 3-i$). Since $L(w_j) \cap N^+[w_i] = \emptyset$ and every $s \in L(w_j)$ hits $\ge 1$ vertex of $U(v)$, at least $1$ vertex of $U(v)$ lies outside $S_{\mathrm{init}}(w_i)$.
    - If $v \notin S_{\mathrm{init}}(w_i)$: $|S_{\mathrm{init}}(w_i)| \le (|U(v)| - 1) + d^+(z_i) \le 1 + 6 = 7 < 8 = d^+(w_i) + 2$, contradicting Theorem 3.B at $w_i$.
    - If $v \in S_{\mathrm{init}}(w_i)$: then $N^-(v) \subseteq N^+(w_i)$ is disjoint from $L(w_j)$, so no $s \in L(w_j)$ hits $v$. Thus every $s \in L(w_j)$ hits $2$ vertices of $U(v)$ (impossible if $|U(v)| = 1$; if $|U(v)| = 2$, both vertices of $U(v)$ lie outside $S_{\mathrm{init}}(w_i)$), and $w_j \in U(w_i)$ (as $v \to w_j$ and $w_j \notin N^+[w_i]$), giving $9 = 6 + 2 + 1 \le |S_{\mathrm{init}}(w_i)| \le 1 + d^+(z_i) \le 7$, contradiction!
  - **Case B (`(9, 5, 4, 0, 0, 0, 1)`, survivor 2):** If $z_1 \neq w_2$, Case A kills $w_1$ identically. If $z_1 = w_2$, then $w_1 \to w_2$, so $L(w_2) \subseteq S_{\mathrm{init}}(w_1)$. Every $t \in L(w_2)$ has $d^+(t) = 2$ and $N^+(t) = \{v, u\}$ (where $U(v) = \{u\}$), both outside $N^+[w_1]$, so $\{v, u\} \subseteq U(w_1)$ and $|U(w_1)| \ge 2$. Theorem 3.B at $w_1$ then requires $|S_{\mathrm{init}}(w_1)| \ge 6 + 2 + 2 = 10 > (1 + 1) + 6 = 8$, contradiction!
- Exhaustive check yields **0 survivors** (Suite 5). $\blacksquare$

---

## 5. Verification Summary (`verify_all.py`)

| Suite | Target | Exact Result |
| --- | --- | --- |
| Suite 1 | Catch #0 exact witnesses ($s_1 \not\to v$ & $s_1 \to v$, $n=28$, $\Delta^+=6$) | Both fail naive lift (exact $M_{\mathrm{split}}$ uncovered); both solved by $B_2$-Peeling Lift (`|Q|=12, 11 <= 14`) — **PASS** |
| Suite 2 | Constructive lifts: Thm 3.B (268), No-$v$-in-$S_{\mathrm{init}}(s_1)$, Thm 1.1++ (2,500) | 0 failures (1,494 Case 1, 1,006 Case 2; 1,154 digon, 561 sink, 98 $M_{\mathrm{split}}>0$, 163 $I_{\mathrm{bad}}>0$, 1,064 $U_{\mathrm{new}}>0$) — **PASS** |
| Suite 3 | Unconditional Thm 2.A (even-$n$ oriented $\Delta^+ \le 6 \implies \delta^+ \ge 3$) | $d^+=1$ Sperner ($\ell \in \{4..7\}$) + $d^+=2$ (13 configs $\to$ 0 survivors) — **PASS** |
| Suite 4 | **NEW** Unconditional Thm 2.B (even-$n$ oriented $\Delta^+ \le 6 \implies \delta^+ \ge 4$) | 566 $d^+=3$ configs $\to$ 10 tuples $\to$ **0 survivors** — **PASS** |
| Suite 5 | **NEW** Unconditional Thm 2.C (odd-$n$ oriented SF $\Delta^+ \le 6 \implies \delta^+ \ge 3$) | $d^+=1$ (6 lines) + 34 $d^+=2$ configs $\to$ 4 configs $\to$ **0 survivors** — **PASS** |
| Suite 6 | Nuclear Leaf-Cascade 3v digon witness + $U(v)$-Cap (1,000 random ori digraphs) | 3v witness confirmed; $a+e=0$ (5,068 checks) & $a+e=1$ (7,744 checks), 0 failures — **PASS** |
