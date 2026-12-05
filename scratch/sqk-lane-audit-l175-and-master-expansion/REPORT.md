# SQK Lane 178 Report: Independent Audit of Lane 175, Master Fractional Disjoint-Expansion Boundary, and Complete $W_1 = \emptyset$ Closure at Even-$n$ Oriented $\Delta^+ \le 6$

## Executive Summary

1. **Target 1 — Independent Audit of Lane 175 (4/4 Main Theorems: 100% AIRTIGHT, with 2 explicit scope sharpenings):**
   - **Theorem 1 ($I_{\mathrm{bad}} \subseteq U(s_1)$ Absorption & Resurrected $Z^*$-Cascade):** **AIRTIGHT.** Every uncovered isolated source $y \in I_{\mathrm{bad}}$ of $R^{(2)}$ belongs to $U(s_1) \cap V(R^{(2)})$ (holds with arbitrary digons and sinks). Retaining $-|U(s_1)|$ in Theorem 3.B at $s_1$ gives $|I_{\mathrm{bad}}| - |U(s_1)| \le 0$ with zero double-counting (any vertices of $U(s_1)$ in $N^+[v] \cup S_{\mathrm{init}}(v) \cup U(v)$ only make $|I_{\mathrm{bad}}| - |U(s_1)|$ strictly more negative). The general inequality $|S_{\mathrm{init}}(v)| + c_1 \ge 2d^+(s_1) + 3 + 2e$ holds even with digons and sinks; the $d^+(v)=1$ specialization $\ell(w) \ge d^+(s_1) + |A_1| + 4 + 2e \ge 6 + 2e$ requires orientation (a digon $s_1 \leftrightarrow w$ allows $c_1 \ge 1$).
   - **Lemma 1 ($r(w) \ge 1$) & Corollaries:** **AIRTIGHT.** Proved in 4 lines from Theorem 3.B at $v$ and $w$ ($4 + 2e \le 0$); in fact holds with arbitrary digons and sinks for both parities. Seals $\delta^+(D) \ge 2$ for **100% of even-$n$ oriented $\Delta^+ \le 10$** (zero sink-free assumption) and **100% of odd-$n$ oriented SF $\Delta^+ \le 6$** (Theorem 4).
   - **Theorem 2 (Master Fractional Disjoint-Expansion):** **AIRTIGHT** (exact scope note: requires $d^+(y) \ge 1$ on odd $n$, completely unconditional on even $n$; holds with arbitrary digons, sinks elsewhere, and disconnected/non-SC digraphs). Proved via an **exact algebraic identity** showing that Theorem 2 for *all* $\alpha : V \to [0,1]$ is equivalent to a single inequality (`Thm2-Sharp`, at $\alpha \equiv 1$ before loosening $N^+[y]$), which is a 3-line corollary of Theorem 3.B.
   - **Theorem 3 ($W_1 = \emptyset \implies \delta^+(D) \ge 4$ for even-$n$ oriented $\Delta^+ \le 7$):** **AIRTIGHT** (depends on Theorem 1; $U(v) \ne \emptyset$ and $c_1 = 0$ at $d^+(v) = 3$ verified from first principles).

2. **Target 2.1 — Exact Boundary & Farkas Analysis of Master Fractional Disjoint-Expansion:**
   - **Refutation of universal impossibility via MFDE / Theorem 2 / Theorem 3.B alone:** Finite oriented source-free sink-free digraphs $H(m, k, L)$ and $H_2(m, d, L)$ satisfy **Full Theorem 3.B** (hence **ALL** of Theorem 2 for every $\alpha \in [0, 1]^V$, `MFDE-1`, `W1-Exp`, and even Theorem 1):
     - $H(3, 5, 4)$ ($n = 72$ even, $\Delta^+ = 8$): `min_3B = +1`, `min_Thm2Sharp = +3/2`, `min_MFDE1 = +16/3`, `min_Thm1 >= 0`.
     - $H(3, 4, 5)$ ($n = 75$ odd, $\Delta^+ = 7$): `min_3B = 0`, `min_Thm2Sharp = +3/5`, `min_MFDE1 = +22/5`, `min_Thm1 >= 0`.
     - $H_2(8, 7, 4)$ ($n = 144$ even, **pure $W_2$**, $\Delta^+ = 15$): `min_3B = +2`, `min_Thm2Sharp = +34/9`, `min_MFDE1 = +289/18`.
   - **Exact $\Delta^+ \le 6$ boundary for `MFDE-1`:** $H(3, 3, 4)$ ($n = 48$ even, **$\Delta^+ = 6$**) satisfies **both** `MFDE-1` (`min = +3/2`, global sum $324 \ge 144$) and `W1-Exp` ($\alpha = \mathbf{1}_{W_1}$, `min = 0`), while failing `Thm2-Sharp` (`min = -9/4`) and Theorem 3.B (`min = -3`). Similarly $H(3, 2, 5)$ ($n = 45$ odd, **$\Delta^+ = 5$**) satisfies `MFDE-1` (`min = +2/3`).
   - **Exact Farkas obstruction:** Every vertex $u$ with $d^-(u) > \Delta^+$ has column sum $m(u) = |\{y : u \in S_{\mathrm{init}}(y)\}| = 0$, so $(M+I)^T \pi = c \mathbf{1}$ forces $(1 + mk)\pi_s = (1 - m)c < 0$ for $m \ge 2$ — no nonnegative stationary measure $\pi \ge 0$ exists. What kills $H(m, k, L)$ as an actual SQK min-CE is **Lemma B1 (Dominated-Twin)** and **1-Seed Hit-Capability** (it has an explicit independent QK of size $2m = 6 \ll 36 = n/2$).

3. **Target 2.2 — New Theorem B (Complete 100% $W_1 = \emptyset$ Closure for Even-$n$ Oriented $\Delta^+(D) \le 6$):**
   - Extending Lane 175 Theorem 3 ($\delta^+ \ge 4$), we prove **New Theorem B**: **NO even-$n$ oriented hereditary SQK minimum counterexample with $\Delta^+(D) \le 6$ (zero sink-free assumption) can have $W_1 = \emptyset$ ($\delta^-(D) \ge 2$).**
   - Combined with Lane 173 Theorem D (pure $W_1$-driven impossible), every hypothetical even-$n$ oriented $\Delta^+ \le 6$ min-CE must be genuinely mixed ($W_1 \ne \emptyset$ and $\exists v : S_{\mathrm{init}}(v) \cap W_{\ge 2} \ne \emptyset$), with $\delta^+ \ge 2$ and $\Delta^- \ge 9$.
   - General mixed $W_1 / W_{\ge 2}$ even-$n$ oriented $\Delta^+ \le 6$ remains **OPEN** (bounded 20s C++17 SA over $n \in \{20, \dots, 48\}$ found 0 witnesses for `Thm2-Sharp` or Theorem 3.B; best deficits $\ge 9.919$ and $\ge 13.0$).

---

## 1. First-Principles Foundations

Let $D = (V, A)$ be a finite loopless source-free digraph of order $n = |V|$ with parity $e = 1$ if $n$ is even and $e = 0$ if $n$ is odd. $D$ is a **hereditary SQK minimum counterexample** (min-CE) if every proper source-free induced subdigraph $H \subsetneq D$ has an independent out-quasi-kernel $Q_H$ ($V(H) = Q_H \cup N^+_H(Q_H) \cup N^{++}_H(Q_H)$) with $2|Q_H| \le |V(H)|$, whereas every independent out-quasi-kernel $Q$ of $D$ satisfies $2|Q| \ge n + 1 + e$.

For any $y \in V(D)$, define:
- $N^+[y] := \{y\} \cup N^+_D(y)$ (size $d^+(y) + 1$),
- $S_{\mathrm{init}}(y) := \{s \in V \setminus N^+[y] : N^-_D(s) \subseteq N^+[y]\}$ (automatically an independent set since $N^-_D(s) \subseteq N^+[y]$ and $S_{\mathrm{init}}(y) \cap N^+[y] = \emptyset$),
- $U(y) := N^+_D(S_{\mathrm{init}}(y)) \cap (V \setminus (N^+[y] \cup S_{\mathrm{init}}(y)))$.

### Proposition 0.1 (Theorem 3.B — Universal $S_v$-Union Bound, First-Principles Proof)
In any hereditary SQK min-CE $D$ of order $n$ (parity $e$), for every vertex $v \in V(D)$ (with $d^+(v) \ge 1$ when $n$ is odd; unconditional on even $n$, where sinks are automatically excluded),
$$|S_{\mathrm{init}}(v)| - |U(v)| \ge d^+(v) + 2 + e.$$

**Proof.** Start with $R := D - N^+[v]$ (whose sources are $S_{\mathrm{init}}(v)$) and run Two-Phase Greedy Source-Peeling:
- **Phase 1:** Process each $s \in S_{\mathrm{init}}(v)$: if $d^+_R(s) \ge 1$, add $s$ to $Q_0^{(1)}$, add $N^+_R(s)$ to $P_0^{(1)}$, and delete $\{s\} \cup N^+_R(s)$ from $R$; else ($d^+_R(s) = 0$) add $s$ to $S_{\mathrm{rem}}$ and delete $s$. Since $S_{\mathrm{init}}(v)$ is independent and has no in-neighbors in $R$, every $s \in S_{\mathrm{init}}(v)$ lies in $Q_0^{(1)} \sqcup S_{\mathrm{rem}}$ and $P_0^{(1)} = U(v)$ exactly.
- **Phase 2:** While $R$ has a source $x$, if $d^+_R(x) \ge 1$, add $x$ to $Q_0^{(2)}$, add $N^+_R(x)$ to $P_0^{(2)}$, and delete $\{x\} \cup N^+_R(x)$; else ($d^+_R(x) = 0$) add $x$ to $I_{\mathrm{cov}}$ and delete $x$. Every $x \in I_{\mathrm{cov}}$ had an in-neighbor deleted earlier that could not be in $S_{\mathrm{rem}} \cup I_{\mathrm{cov}}$ (out-degree $0$ when deleted) nor in $Q_0 := Q_0^{(1)} \cup Q_0^{(2)}$ (whose out-neighborhood was deleted simultaneously), so $x \in N^+_D(P_0)$ where $P_0 := P_0^{(1)} \cup P_0^{(2)} = N^+(Q_0)$ — hence $x$ is covered at distance $2$ by $Q_0$.

The remaining subdigraph $R_{\mathrm{sf}} := R$ is source-free with $|V(R_{\mathrm{sf}})| < n$, so it has an independent QK $Q_R$ with $2|Q_R| \le |V(R_{\mathrm{sf}})|$.
- **Case 1 ($(Q_0 \cup Q_R) \cap N^-(v) = \emptyset$):** $Q := \{v\} \cup Q_0 \cup Q_R$ is an independent QK of $D$ ($v$ covers $N^+[v]$ in $\le 1$ step and $S_{\mathrm{rem}} \subseteq S_{\mathrm{init}}(v)$ in $2$ steps) with
  $$2|Q| \le 2 + 2|Q_0| + |V(R_{\mathrm{sf}})| = n + 1 - d^+(v) - (|P_0| - |Q_0|) - |I_{\mathrm{cov}}| - |S_{\mathrm{rem}}| \le n + 1 - d^+(v).$$
  This gives $2|Q| \le n$ whenever $d^+(v) \ge 1$, and also when $d^+(v) = 0$ and $n$ is even (since $2|Q|$ is even), contradicting min-CE. (For odd $n$ and a sink $d^+(v)=0$, $2|Q| \le n+1$ does not contradict min-CE, so $d^+(v) \ge 1$ is required.)
- **Case 2 ($(Q_0 \cup Q_R) \cap N^-(v) \ne \emptyset$):** $Q := Q_0 \cup S_{\mathrm{rem}} \cup Q_R$ is an independent QK of $D$ (covering $v$ in $1$ step and $N^+(v)$ in $2$ steps). Using $|Q_0^{(1)}| + |S_{\mathrm{rem}}| = |S_{\mathrm{init}}(v)|$ and $|P_0^{(1)}| = |U(v)|$:
  $$n + 1 + e \le 2|Q| \le n - d^+(v) - 1 + |S_{\mathrm{init}}(v)| - |U(v)| - (|P_0^{(2)}| - |Q_0^{(2)}|) - |I_{\mathrm{cov}}|.$$
  Since $|P_0^{(2)}| \ge |Q_0^{(2)}|$ and $|I_{\mathrm{cov}}| \ge 0$, we obtain $|S_{\mathrm{init}}(v)| - |U(v)| \ge d^+(v) + 2 + e$. $\blacksquare$

### Proposition 0.2 (Lemma B1 — Even-$n$ Dominated-Twin Exclusion)
In any even-$n$ hereditary SQK min-CE $D$ (arbitrary digons/sinks), there do not exist distinct vertices $x, y$ with $N^-(x) = N^-(y)$ and $N^+(x) \subseteq N^+(y)$.

**Proof.** Since $N^-(x) = N^-(y)$ and $D$ is loopless, $x$ and $y$ are non-adjacent. Deleting $x$ leaves a source-free subdigraph $H = D - \{x\}$ of odd order $n-1$ (any $u \in N^+(x)$ also has $y \in N^-(u)$), so $H$ has an independent QK $Q_H$ with $2|Q_H| \le n-1$, hence $2|Q_H| \le n-2$. If $Q_H$ covers $x$ in $\le 2$ steps, $Q_H$ contradicts min-CE. Otherwise $Q_H$ does not reach $x$ in $1$ or $2$ steps, hence does not reach $y$ in $1$ or $2$ steps (as $N^-(x) = N^-(y)$), forcing $y \in Q_H$. Then $Q_H$ has no arc to $x$ and $x$ has no arc to $Q_H$ (as $N^+(x) \subseteq N^+(y)$), so $Q := Q_H \cup \{x\}$ is an independent QK of $D$ with $2|Q| \le n$, contradiction. $\blacksquare$

---

## 2. Target 1: Independent Audit of Lane 175's Four Main Theorems

### 2.1 Audit of Theorem 1 ($I_{\mathrm{bad}} \subseteq U(s_1)$ Absorption & Resurrected $Z^*$-Cascade) — **AIRTIGHT**

**Setup.** Let $v \in V(D)$ have $d^+(v) \ge 1$ and $U(v) \ne \emptyset$, and pick $s_1 \in S_{\mathrm{init}}(v)$ with $A_1 := N^+_D(s_1) \cap U(v) \ne \emptyset$ (so $d^+(s_1) \ge |A_1| \ge 1$).
In the peeling of $R^{(0)} = D - N^+[v]$:
1. **Phase 1:** Peel $s_1$ first (putting $s_1 \in Q_0^{(1)}$, $A_1 \subseteq P_0^{(1)}$), then peel $S_{\mathrm{init}}(v) \setminus \{s_1\}$ greedily as in Proposition 0.1. The remaining digraph is $R^{(1)}(v) = D - (N^+[v] \cup S_{\mathrm{init}}(v) \cup U(v))$.
2. **Phase 2 (Peel $Z^*$):** Set $Z^* := S_{\mathrm{init}}(s_1) \cap V(R^{(1)}(v))$. Every $z \in Z^*$ has $N^-_D(z) \subseteq N^+[s_1] \subseteq N^+[v] \cup S_{\mathrm{init}}(v) \cup A_1$, so $z$ is a source of $R^{(1)}(v)$. Moreover $N^-_D(z) \not\subseteq N^+[v]$ (since $z \notin S_{\mathrm{init}}(v)$), so $z$ has an in-neighbor in $A_1 \subseteq P_0^{(1)}$ and is covered at distance $2$ by $s_1 \in Q_0^{(1)}$. Since $Z^* \subseteq S_{\mathrm{init}}(s_1)$ is independent, processing $z \in Z^*$ sequentially leaves every $z$ in $R$:
   - If $d^+_R(z) = 0$: delete $z$ into $I_{\mathrm{cov}}^{(2)}$ (saves $+1$, creates $0$ new sources).
   - If $d^+_R(z) \ge 2$: add $z$ to $Q_0^{(2)}$, add $N^+_R(z)$ to $P_0^{(2)}$, delete $\{z\} \cup N^+_R(z)$ (saves $d^+_R(z) - 1 \ge 1$, creates only distance-$2$ covered sources).
   - If $d^+_R(z) = 1$ ($z \in Z^*_{\mathrm{deg}=1}$): delete $z$ into $I_{\mathrm{cov}}^{(2)}$ (saves $+1$, may create at most $1$ uncovered source in $R^{(2)}$).
3. **Phase 3:** Run greedy non-isolated source-peeling on $R^{(2)}$. Any isolated source $y$ of $R$ that is not in $N^+_D(P_0^{(1)} \cup P_0^{(2)})$ is placed into $I_{\mathrm{bad}}$.

**Audit Check 1 ($I_{\mathrm{bad}} \subseteq U(s_1) \cap V(R^{(2)})$ — digons & sinks checked):**
Take any $y \in I_{\mathrm{bad}}$.
- $y \notin N^+[s_1]$: since $N^+[s_1] \subseteq N^+[v] \cup S_{\mathrm{init}}(v) \cup U(v)$ and $y \in V(R^{(2)}) \subseteq V(R^{(1)}(v)) = V \setminus (N^+[v] \cup S_{\mathrm{init}}(v) \cup U(v))$.
- $y \notin S_{\mathrm{init}}(s_1)$: since $Z^* = S_{\mathrm{init}}(s_1) \cap V(R^{(1)}(v))$ was completely removed before $R^{(2)}$.
- $y \in N^+_D(S_{\mathrm{init}}(s_1))$: $y$ was not a source of $R^{(1)}(v)$ (otherwise $N^-_D(y) \cap U(v) \ne \emptyset$, making $y \in N^+(P_0^{(1)})$ covered at distance $2$, contradicting $y \in I_{\mathrm{bad}}$). Nor did $y$ become a source from Phase 3's $Q_0^{(2)} \cup P_0^{(2)}$ or $Z^*_{\ge 2}$ (that would put $y \in N^+(P_0^{(2)})$, covered). Hence $y$ has an in-neighbor $z \in Z^*_{\mathrm{deg}=1} \subseteq S_{\mathrm{init}}(s_1)$.
Thus **$I_{\mathrm{bad}} \subseteq U(s_1) \cap V(R^{(2)})$** and **$|I_{\mathrm{bad}}| \le |Z^*_{\mathrm{deg}=1}| \le |Z^*|$** unconditionally (arbitrary digons and sinks).

**Audit Check 2 (No Double-Counting in Combining with Theorem 3.B at $s_1$):**
- In **Subcase 1b** ($(Q_0 \cup I_{\mathrm{bad}} \cup Q_R) \cap N^-(v) = \emptyset$), $Q = \{v\} \cup Q_0 \cup I_{\mathrm{bad}} \cup Q_R$ satisfies $2|Q| - n \le 1 - d^+(v) - (|Z^*| - |I_{\mathrm{bad}}|) \le 0$, ruled out since $d^+(v) \ge 1$ and $|I_{\mathrm{bad}}| \le |Z^*|$.
- Hence **Case 2** holds, giving the Repaired $Z^*$-Cascade inequality:
  $$|S_{\mathrm{init}}(v)| - |U(v)| - |Z^*| + |I_{\mathrm{bad}}| \ge d^+(v) + 2 + e. \tag{1}$$
- Partition $S_{\mathrm{init}}(s_1) = C_0 \sqcup C_1 \sqcup C_U \sqcup Z^*$, where $C_0 = S_{\mathrm{init}}(s_1) \cap N^+[v]$, $C_1 = S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)$ ($|C_1| = c_1$), and $C_U = S_{\mathrm{init}}(s_1) \cap U(v) \subseteq U(v) \setminus A_1$. Substituting $|Z^*| = |S_{\mathrm{init}}(s_1)| - |C_0| - c_1 - |C_U|$ into (1) and adding Theorem 3.B at $s_1$ ($|S_{\mathrm{init}}(s_1)| - |U(s_1)| \ge d^+(s_1) + 2 + e$, valid since $d^+(s_1) \ge 1$):
  $$|S_{\mathrm{init}}(v)| - (|U(v)| - |C_U|) + |C_0| + c_1 + \underbrace{(|I_{\mathrm{bad}}| - |U(s_1)|)}_{\le 0} \ge d^+(v) + d^+(s_1) + 4 + 2e.$$
  Any vertices of $U(s_1)$ lying outside $I_{\mathrm{bad}}$ (including $U(s_1) \cap (N^+[v] \cup S_{\mathrm{init}}(v) \cup U(v))$) only make $|I_{\mathrm{bad}}| - |U(s_1)|$ strictly *more negative*, so there is zero double-counting. Using $|U(v)| - |C_U| \ge |A_1|$:
  $$|S_{\mathrm{init}}(v)| + c_1 \ge (d^+(v) - |C_0|) + d^+(s_1) + |A_1| + 4 + 2e. \tag{2}$$
- **General bound:** If $s_1 \to v$, then $v \notin C_0$ and $C_0 \subseteq N^+(v) \setminus N^+(s_1)$, so $d^+(v) - |C_0| \ge |N^+(s_1) \cap N^+(v)| = d^+(s_1) - |A_1| - 1$. If $s_1 \not\to v$, then $C_0 \subseteq \{v\}$ ($|C_0| \le 1$) and $d^+(v) \ge |N^+(s_1) \cap N^+(v)| = d^+(s_1) - |A_1|$, so again $d^+(v) - |C_0| \ge d^+(s_1) - |A_1| - 1$. Substituting into (2) gives
  $$|S_{\mathrm{init}}(v)| + c_1 \ge 2 d^+(s_1) + 3 + 2e$$
  (holds even with digons and sinks).
- **$d^+(v) = 1$ specialization ($N^+(v) = \{w\}$, oriented $D$):** $|C_0| \le d^+(v) = 1$, $|S_{\mathrm{init}}(v)| = \ell(w)$, and orientation ($w \to s_1 \implies s_1 \not\to w$) forces $c_1 = 0$. Hence (2) gives $\ell(w) \ge d^+(s_1) + |A_1| + 4 + 2e \ge 6 + 2e$. *(Scope note: orientation is needed for $c_1 = 0$; a digon $s_1 \leftrightarrow w$ permits $c_1 \ge 1$, verified in `verify_all.py` Suite 1.)*

### 2.2 Audit of Lemma 1 ($r(w) \ge 1$) & Corollaries — **AIRTIGHT**

**Proof of Lemma 1 (4 lines, arbitrary $\Delta^+$, both parities, even with digons & sinks):**
Suppose $d^+(v) = 1$ with $N^+(v) = \{w\}$, and suppose for contradiction $r(w) := d^+(w) - \ell(w) = 0$, so $N^+(w) = L(w)$.
- For oriented $D$, $v \notin N^+(w)$, so $S_{\mathrm{init}}(v) = L(w)$. By Theorem 3.B at $v$ ($d^+(v)=1$), $|L(w)| - |U(v)| \ge 3 + e$, so $d^+(w) = |L(w)| \ge 3 + e \ge 1$.
- By Theorem 3.B at $w$ ($d^+(w) \ge 1$), $|S_{\mathrm{init}}(w)| \ge d^+(w) + 2 + e = |L(w)| + 2 + e$.
- Since $N^+[w] = \{w\} \cup L(w)$ and $N^+(w) = L(w)$, no $x \notin N^+[w]$ has $w$ as an in-neighbor, so every $x \in S_{\mathrm{init}}(w)$ has $\emptyset \ne N^-(x) \subseteq L(w) = S_{\mathrm{init}}(v)$, forcing $S_{\mathrm{init}}(w) \subseteq U(v) \cup \{v\}$, hence $|S_{\mathrm{init}}(w)| \le |U(v)| + 1$.
- Combining gives $|L(w)| + 2 + e \le |U(v)| + 1 \le |L(w)| - (3 + e) + 1 = |L(w)| - 2 - e \implies 4 + 2e \le 0$, contradiction. (With a digon $w \to v$ and $d^-(v) = 1$, $|L(w)| = |S_{\mathrm{init}}(v)| + 1$ and $v \notin S_{\mathrm{init}}(w)$, yielding $6 + 2e \le 0$.) $\blacksquare$

**Corollaries (both airtight):**
- **Even-$n$ oriented $\Delta^+ \le 10$ (zero SF assumption) $\implies \delta^+(D) \ge 2$:** Sinks are excluded by Proposition 0.1. For $d^+(v) = 1$, $N^+(v) = \{w\}$, Sperner's theorem via Lemma B1 on $U(v) \cup \{v\}$ excludes $\ell(w) \in \{4, 5, 6, 7\}$ ($\binom{u+1}{\lfloor(u+1)/2\rfloor} \in \{1, 2, 3, 6\} < \{4, 5, 6, 7\}$). For $\ell(w) \in \{8, 9\}$, Theorem 1 forces $d^+(s_1) + |A_1| \le \ell(w) - 6 \le 3 \implies |A_1| = 1$, and Lemma B1 allows at most $1$ of $\{u_i\}, \{u_i, v\}$ per $u_i \in U(v)$ plus at most $1$ vertex $\{v\}$, giving $\ell(w) \le 1 + (\ell(w) - 4) = \ell(w) - 3 < \ell(w)$, contradiction. Thus $\ell(w) \ge 10$, and Lemma 1 gives $d^+(w) = \ell(w) + r(w) \ge 11 > 10$.
- **Odd-$n$ oriented SF $\Delta^+ \le 6$ (Theorem 4) $\implies \delta^+(D) \ge 2$:** If $d^+(v) = 1, N^+(v) = \{w\}$, then $U(v) = \emptyset$ forces $N^+(s) = \{v\}$ for all $s \in L(w)$ (by SF and orientation), giving $|S_{\mathrm{init}}(s)| \le 1 < 3$, contradicting Theorem 3.B at $s$. Hence $U(v) \ne \emptyset$, Theorem 1 ($e=0$) gives $\ell(w) \ge 6$, and Lemma 1 gives $d^+(w) \ge 7 > 6$.

### 2.3 Audit of Theorem 2 (Master Fractional Disjoint-Expansion) — **AIRTIGHT**

**Exact Algebraic Identity:** For any source-free digraph $D$, any $y \in V(D)$, and any $\alpha : V \to [0, 1]$, since $S_{\mathrm{init}}(y)$ is independent ($N^-(u) \cap S_{\mathrm{init}}(y) = \emptyset$ for all $u \in S_{\mathrm{init}}(y)$) and $N^-(u) \cap S_{\mathrm{init}}(y) \ne \emptyset \iff u \in U(y)$ for $u \notin N^+[y] \cup S_{\mathrm{init}}(y)$:
$$\sum_{s \in S_{\mathrm{init}}(y)} (1 - g_\alpha(s)) + \sum_{u \in N^+[y]} \alpha(u)\frac{|N^-(u) \cap S_{\mathrm{init}}(y)|}{d^-(u)} = |S_{\mathrm{init}}(y)| - \sum_{u \in U(y)} \alpha(u)\frac{|N^-(u) \cap S_{\mathrm{init}}(y)|}{d^-(u)}. \tag{ID}$$
Since $0 \le \alpha(u) \le 1$ and $|N^-(u) \cap S_{\mathrm{init}}(y)| \le d^-(u)$, the RHS is $\ge |S_{\mathrm{init}}(y)| - |U(y)| \ge d^+(y) + 2 + e$ by Theorem 3.B (requiring $d^+(y) \ge 1$ on odd $n$, unconditional on even $n$; holds with arbitrary digons, sinks elsewhere, and disconnected/non-SC digraphs).
At $\alpha \equiv 1$, every $u \in N^+(y)$ has $y \in N^-(u) \setminus S_{\mathrm{init}}(y)$, so $|N^-(u) \cap S_{\mathrm{init}}(y)| \le d^-(u) - 1$; summing over $u \in N^+[y]$ yields $\sum_{u \in N^+[y]} |N^-(u) \cap S_{\mathrm{init}}(y)|/d^-(u) \le 1 + \sum_{u \in N^+(y)} (1 - 1/d^-(u)) = d^+(y) + 1 - g(y)$, giving $\sum_{s \in S_{\mathrm{init}}(y)} (1 - g(s)) \ge g(y) + 1 + e$ (`MFDE-1`). *(Scope note: on odd $n$ at a sink $y$, $S_{\mathrm{init}}(y) = \emptyset$ and $g(y) = 0 < 1$, so $d^+(y) \ge 1$ is necessary on odd $n$.)*

### 2.4 Audit of Theorem 3 ($W_1 = \emptyset \implies \delta^+(D) \ge 4$ for even-$n$ oriented $\Delta^+ \le 7$) — **AIRTIGHT**

- $\delta^+ \ge 2$ holds by Corollary 1; $d^+(v) = 2$ with $\delta^- \ge 2$ forces all $s \in S_{\mathrm{init}}(v)$ to share $N^-(s) = N^+(v)$, so Lemma B1 Sperner gives $u \ge 4 \implies |S_{\mathrm{init}}(v)| \ge 9 > 7$ (hence $\delta^+ \ge 3$ for $\Delta^+ \le 8$).
- For $d^+(v) = 3$: every $s \in S_{\mathrm{init}}(v)$ has $d^-(s) \ge 2$ inside $N^+(v)$ (size $3$), so orientation gives $|N^+(s) \cap N^+(v)| \le 1$, hence $|N^+(s) \cap N^+[v]| \le 2 < 3 \le \delta^+$ (forcing $U(v) \ne \emptyset$) and $c_1(s) = 0$ (no $z \in S_{\mathrm{init}}(v)$ has $d^-(z) \ge 2$ inside a set of size $\le 1$). Theorem 1 gives $|S_{\mathrm{init}}(v)| \ge 2(3) + 5 = 11$, contradicting the arc-budget $2|S_{\mathrm{init}}(v)| \le 3\Delta^+(D) \le 21 < 22$. $\blacksquare$

---

## 3. Target 2.1: Global Averaging, Farkas Analysis & Exact Boundary of Master Fractional Disjoint-Expansion

### 3.1 Exact Collapse of the Universal $\alpha$-Family
By the exact identity `(ID)`, minimizing the LHS of Theorem 2 over all $\alpha : V \to [0, 1]$ is achieved at $\alpha \equiv 1$ (equivalently $\alpha = \mathbf{1}_{U(y)}$), reducing the entire $\alpha$-family to one inequality per vertex:
$$|S_{\mathrm{init}}(y)| - \sum_{u \in U(y)} \frac{|N^-(u) \cap S_{\mathrm{init}}(y)|}{d^-(u)} \ge d^+(y) + 2 + e. \tag{Thm2-Sharp}$$
In particular, Theorem 3.B $\implies$ `Thm2-Sharp` ($\iff$ Theorem 2 for all $\alpha \in [0, 1]^V$) $\implies$ `MFDE-1` and `W1-Exp` ($\alpha = \mathbf{1}_{W_1}$).

### 3.2 Explicit Oriented SF Witnesses (Arbitrary $\Delta^+$ and $\Delta^+ \le 6$)
Define the cyclic hub-leaf digraph $H(m, k, L)$ ($L \ge 4$, $n = Lm(k+1)$, oriented, source-free, sink-free, $\Delta^+ = m + k$, $\delta^+ = m$): cluster $i \in \mathbb{Z}_L$ has $m$ hubs $H_i$ and $k$ private leaves $L_i(h)$ per hub $h \in H_i$; arcs are $h \to L_i(h)$, $H_i \to H_{i+1}$, and $L_i \to H_{i+1}$. Define the pure-$W_2$ analogue $H_2(m, d, L)$ ($d = c(m-1)$) with $b = c\binom{m}{2}$ degree-$2$ vertices $B_i$ per cluster instead of leaves. Exact `Fraction` verification (`verify_all.py` Suite 3):

| Witness | $n$ ($e$) | $\Delta^+ / \delta^+$ | $\Delta^- / \delta^-$ | `min 3B` | `min Thm2-Sharp` | `min MFDE-1` | `min W1-Exp` | `min Thm 1` | Global sum vs $n(2+e)$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $H(3,5,4)$ | 72 (1) | $8 / 3$ | $18 / 1$ | $+1$ | $+3/2$ | $+16/3$ | $+4$ | $+4$ | $900 \ge 216$ |
| $H(3,4,5)$ | 75 (0) | $7 / 3$ | $15 / 1$ | $0$ | $+3/5$ | $+22/5$ | $+3$ | $+3$ | $720 \ge 150$ |
| $H(3,3,4)$ | 48 (1) | $6 / 3$ | $12 / 1$ | $-3$ | $-9/4$ | $+3/2$ | $0$ | $-2$ | $324 \ge 144$ |
| $H(3,2,5)$ | 45 (0) | $5 / 3$ | $9 / 1$ | $-4$ | $-3$ | $+2/3$ | $-1$ | $-3$ | $180 \ge 90$ |
| $H_2(8,7,4)$ | 144 (1) | $15 / 8$ | $36 / 2$ | $+2$ | $+34/9$ | $+289/18$ | $+10$ | $+7$ | $3136 \ge 432$ |

### 3.3 Exact Farkas Explanation & What Breaks $H(m, k, L)$
For any source-free digraph $D$, the multiplicity $m(s) = |\{y \in V : s \in S_{\mathrm{init}}(y)\}|$ satisfies
$$\{y \in V : s \in S_{\mathrm{init}}(y)\} = \left(\bigcap_{w \in N^-(s)} N^-(w)\right) \setminus \{s\},$$
so **every vertex $h$ with $d^-(h) > \Delta^+(D)$ has $m(h) = 0$**. In $H(m, k, L)$ with $m \ge 2$, every hub $h$ has $m(h) = 0$ while every leaf $s$ has $m(s) = m(k+1)$. Thus in the Farkas dual system $(M + I)^T \pi = c\mathbf{1}$ ($\pi \ge 0$), every hub column gives $\pi_h = c$, and every leaf column gives $(1 + mk)\pi_s + m\pi_h = c \implies (1 + mk)\pi_s = (1 - m)c < 0$, proving no nonnegative stationary measure $\pi \ge 0$ exists! Consequently, global averaging / spectral / LP arguments on `MFDE-1`, `Thm2-Sharp`, or even Theorem 3.B alone cannot rule out arbitrary-$\Delta^+$ oriented SF digraphs (nor can `MFDE-1` + `W1-Exp` alone rule out even-$n$ $\Delta^+ \le 6$).

**What breaks $H(m, k, L)$ as an actual SQK min-CE:**
1. **Lemma B1 (Dominated-Twin):** Every hub's $k$ leaves are exact twins ($N^-(s) = \{h\}$, $N^+(s) = H_{i+1}$).
2. **1-Seed Hit-Capability & explicit small QK:** $Q = H_0 \cup H_2$ is an independent QK of $H(3, 5, 4)$ of size $6 \ll 36 = n/2$.

---

## 4. Target 2.2: Complete $W_1 = \emptyset$ Closure for Even-$n$ Oriented $\Delta^+(D) \le 6$

### New Theorem B (Unconditional $W_1 = \emptyset$ Impossibility at Even-$n$ Oriented $\Delta^+ \le 6$)
**No even-$n$ ($e = 1$) oriented hereditary SQK minimum counterexample $D$ with $\Delta^+(D) \le 6$ (zero sink-free assumption) can have $W_1 = \emptyset$ ($\delta^-(D) \ge 2$).**

**Proof.** Suppose for contradiction $D$ is an even-$n$ oriented min-CE with $\Delta^+(D) \le 6$ and $\delta^-(D) \ge 2$. By Theorem 3, $\delta^+(D) \ge 4$. For any vertex $v \in V(D)$, set $s := |S_{\mathrm{init}}(v)|$, $u := |U(v)|$, and for each $w \in N^+(v)$ write $A_w := N^+(w) \cap S_{\mathrm{init}}(v)$ ($a(w) = |A_w|$) and $B_w := N^+(w) \setminus S_{\mathrm{init}}(v)$ ($b(w) = |B_w| = d^+(w) - a(w)$).

**Key Structural Sub-Lemma (for oriented $\delta^- \ge 2$):**
For any $v \in V(D)$ and $w \in N^+(v)$:
1. If $b(w) \le 1$, then $S_{\mathrm{init}}(w) \subseteq \{v\} \cup U(v)$, hence $|S_{\mathrm{init}}(w)| \le 1 + u$.
   *(Proof: any $x \in S_{\mathrm{init}}(w)$ has $N^-(x) \subseteq A_w \cup B_w$ and $d^-(x) \ge 2 > |B_w|$, so $N^-(x) \cap A_w \ne \emptyset \implies x \in N^+(S_{\mathrm{init}}(v)) \subseteq N^+[v] \cup U(v)$. Every $w' \in N^+(v) \setminus \{w\}$ has $v \in N^-(w')$, and orientation $v \to w \implies v \notin N^+[w]$, so $w' \notin S_{\mathrm{init}}(w)$.)*
2. If $b(w) = 2$ (say $B_w = \{z_1, z_2\}$), then every $x \in S_{\mathrm{init}}(w)$ either satisfies $N^-(x) = B_w$ (at most $q \le d^+(z_1) \le 6$ vertices) or $N^-(x) \cap A_w \ne \emptyset$ (at most $1 + u$ vertices in $\{v\} \cup U(v)$), so $|S_{\mathrm{init}}(w)| \le (1 + u) + q$.

Also observe that whenever $d^+(v) = d \in \{4, 5, 6\}$ and $\delta^+(D) \ge d$, every $x \in S_{\mathrm{init}}(v)$ has $|N^+(x) \cap N^+[v]| \le 1 + (d - 2) = d - 1 < d \le d^+(x)$, so $N^+(x) \cap U(v) \ne \emptyset$ and **$U(v) \ne \emptyset$** automatically.

- **Stage 1 ($d^+(v) = 4 \implies \text{contradiction}$, proving $\delta^+(D) \ge 5$):**
  Arc-budget gives $2s \le 4 \cdot 6 = 24 \implies s \le 12$, and Theorem 3.B gives $u \le s - 7 \le 5$. If $b(w) \le 1$ for some $w \in N^+(v)$, then $7 \le d^+(w) + 3 \le |S_{\mathrm{init}}(w)| \le 1 + u \le 6$, contradiction. Thus $b(w) \ge 2 \implies a(w) \le 4$ for all $w \in N^+(v)$, so $2s \le 16 \implies s \le 8$. By Theorem 1, every $s_1 \in S_{\mathrm{init}}(v)$ satisfies $s + c_1(s_1) \ge 2(4) + 5 = 13 \implies c_1(s_1) \ge 5$. Since $d^-(s_1) \ge 2$ and $|N^+(s_1) \cap N^+(v)| \le 2$, $s_1$ has a 2-set $P = N^-(s_1)$ with $\ge 5$ vertices of $S_{\mathrm{init}}(v)$ having $N^- = \overline{P}$; applying the same to one such vertex gives $\ge 5$ vertices with $N^- = P$, so $s \ge 5 + 5 = 10 > 8$, contradiction!

- **Stage 2 ($d^+(v) = 5 \implies \text{contradiction}$, proving $\delta^+(D) \ge 6$):**
  Now $\delta^+(D) \ge 5$. Arc-budget gives $2s \le 30 \implies s \le 15$ and $u \le s - 8 \le 7$. If $b(w) \le 1$, then $8 \le d^+(w) + 3 \le |S_{\mathrm{init}}(w)| \le 1 + u \le 8$, forcing $d^+(w) = 5$ and $s = 15$, impossible since $\sum a(w_j) \le 5 + 4 \cdot 6 = 29 < 30 = 2s$. Thus $b(w) \ge 2 \implies a(w) \le 4$ for all $w \in N^+(v)$, so $2s \le 20 \implies s \le 10$ and $u \le 2$. By Theorem 1, every $s_1 \in S_{\mathrm{init}}(v)$ has $c_1(s_1) \ge 2(5) + 5 - s = 15 - s \ge 5$. Pick $s_1$ with $T = C_1(s_1)$ ($|T| \ge 5$, all $N^-(z) \subseteq N^+(s_1) \cap N^+(v)$ of size $\le 3$) and pick $z \in T$: then $C_1(z)$ ($|C_1(z)| \ge 5$) is disjoint from $T$ (since $N^+(z) \cap (N^+(s_1) \cap N^+(v))$ has size $\le 3 - 2 = 1 < 2$). Hence $s \ge 5 + 5 = 10$, forcing $s = 10$, $u = 2$, $a(w) = 4$, $b(w) = 2$, and $d^+(w) = 6$ for all $w \in N^+(v)$. Applying Part 2 of the Sub-Lemma at $w_1 \in N^+(v)$: $9 + |U(w_1)| \le |S_{\mathrm{init}}(w_1)| \le (1 + 2) + q = 3 + q \implies q \ge 6 + |U(w_1)|$. Since $q \le 6$, this forces $q = 6$ and $|U(w_1)| = 0$: all $6$ vertices with $N^-(x) = B_{w_1}$ have $N^+(x) \subseteq N^+[w_1] \setminus B_{w_1} = \{w_1\} \cup A_{w_1}$ (size $5$), and since $\delta^+ \ge 5$, all $6$ share the exact same $N^+$ and $N^-$, violating Lemma B1!

- **Stage 3 ($d^+(v) = 6$, i.e. $6$-out-regular $\implies \text{contradiction}$):**
  Now $d^+(x) = 6$ for all $x \in V(D)$, so $U(x) \ne \emptyset$ for every $x$.
  *Claim:* No vertex $x$ can satisfy $(|S_{\mathrm{init}}(x)|, |U(x)|) = (10, 1)$.
  *Proof of Claim:* By Theorem 1, every $y_1 \in S_{\mathrm{init}}(x)$ has $c_1(y_1) \ge 2(6) + 5 - 10 = 7$. Pick $y_1 \in S_{\mathrm{init}}(x)$, set $T = C_1(y_1)$ ($|T| \ge 7$), and pick $y_2 \in T$; then $|T \cap C_1(y_2)| \ge 7 + 7 - 10 = 4$. Every $z \in T \cap C_1(y_2)$ has $N^-(z) \subseteq (N^+(y_1) \cap N^+(x)) \cap (N^+(y_2) \cap N^+(x))$, whose size is $\le 4 - 2 = 2$, so all $\ge 4$ vertices share the same $2$-set $P = N^-(z)$. Their out-neighborhoods lie in $(N^+[x] \setminus P) \cup U(x)$, which has size $(7 - 2) + 1 = 6 = d^+(z)$, forcing $\ge 4$ identical twins, violating Lemma B1!
  Now pick any $v \in V(D)$ ($2s \le 36 \implies s \le 18$, $u \le s - 9 \le 9$):
  - If $s = 18$, then $a(w_1) = 6, b(w_1) = 0$, so $|S_{\mathrm{init}}(w_1)| \le 1 + 9 = 10$; since $|U(w_1)| \ge 1$ and $|S_{\mathrm{init}}(w_1)| - |U(w_1)| \ge 9$, this forces $(|S_{\mathrm{init}}(w_1)|, |U(w_1)|) = (10, 1)$, contradicting the Claim!
  - If $s \le 17$, then $u \le 8$. If $b(w) \le 1$, then $|S_{\mathrm{init}}(w)| \le 1 + 8 = 9$, forcing $|U(w)| = 0$, impossible. Thus $b(w) \ge 2 \implies a(w) \le 4$ for all $w \in N^+(v)$, so $2s \le 24 \implies s \le 12$ and $u \le 3$. If $b(w) = 2$, Part 2 of the Sub-Lemma gives $|S_{\mathrm{init}}(w)| \le (1 + 3) + 6 = 10$; since $|U(w)| \ge 1$, this again forces $(|S_{\mathrm{init}}(w)|, |U(w)|) = (10, 1)$, contradicting the Claim! Thus $b(w) \ge 3 \implies a(w) \le 3$ for all $w \in N^+(v)$, giving $2s \le 18 \implies s \le 9 \implies u = 0$, contradicting $U(v) \ne \emptyset$! $\blacksquare$

### Status of General Mixed $W_1 / W_{\ge 2}$ Even-$n$ Oriented $\Delta^+(D) \le 6$
Combining New Theorem B ($W_1 = \emptyset$ impossible) with Lane 173 Theorem D ($S_{\mathrm{init}}(v) \subseteq W_1$ for all $v$ impossible), any hypothetical even-$n$ oriented $\Delta^+ \le 6$ min-CE must be genuinely mixed ($W_1 \ne \emptyset$ and $\exists v : S_{\mathrm{init}}(v) \cap W_{\ge 2} \ne \emptyset$), with $\delta^+ \ge 2$ and $\Delta^- \ge 9$. A bounded 20s C++17 SA search (`probe_d6_sa.cpp`, $n \in \{20, 24, 28, 32, 36, 40, 48\}$) found 0 witnesses for either `Thm2-Sharp` (best deficit $9.919$ at $n=24$) or Theorem 3.B (best deficit $13.0$ at $n=24$); full closure of the mixed $W_1 / W_{\ge 2}$ even-$n$ $\Delta^+ \le 6$ case remains **OPEN**.

---

## 5. Verification Artifacts
- `verify_all.py`: 4 exact integer/`Fraction` verification suites (exit 0).
- `probe_master_expansion.py`: exact `Fraction` sweep of $H(m, k, L)$ and $H_2(m, d, L)$.
- `probe_d6_sa.cpp`: bounded 20s C++17 SA probe for even-$n$ oriented $\Delta^+ \le 6$ (`Thm2-Sharp` and Theorem 3.B).
