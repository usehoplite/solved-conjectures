# SQK Lane 190: Independent Audit of Lane 187, Catch #0 ($M_{\mathrm{split}}$ Gap & Repair), Unconditional Theorems, and $d^+ \in \{2, 3\}$ Tuple Sharpening

**Scope:** All work and artifacts live strictly inside `scratch/sqk-lane-audit-l187-and-even-d6-d3-kill/` (`REPORT.md`, `verify_all.py`). Zero tracked repository or Lean files are modified.

---

## Executive Summary & Audit Verdicts

| Audited / New Item | Status | Summary |
|---|---|---|
| **Super-Sharpened Theorem 1.1+ (L185 / L187)** | **CATCH #0 FOUND & REPAIRED** | Unmodified $R^{(2)}$ black-box lift omits $M_{\mathrm{split}}(v, s_1)$ in Case 2. Refuted as a black-box $R^{(2)}$ lift by two exact even-$n$ oriented SF sink-free $\Delta^+=6$ witnesses satisfying Theorem 3.B at both $v$ and $s_1$: **30v** ($s_1 \not\to v$, unique QK extension has size $17 > 15$) and **28v** ($s_1 \to v$, unique QK extension has size $16 > 14$). Repaired unconditionally with $+|Z_{\mathrm{uncov}} \cap M_{\mathrm{split}}(v, s_1)|$ under $M_{\mathrm{split}}$-first peeling, plus the universal **No-$v$-in-$S_{\mathrm{init}}(s_1)$ Lemma**. |
| **L187 New Lemma 2.1 (Nuclear Leaf-Cascade)** | **CONFIRMED** (minor digon fix) | Purely set-theoretic, 100% unconditional. Exact universal form with digons is $L(w_j) \setminus \{v, s\} \subseteq S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v)$ (3v digon witness $v \leftrightarrow w \leftrightarrow s$ has $v \in L(w) \setminus S_{\mathrm{init}}(v)$); on oriented digraphs $v \notin L(w_j)$ holds automatically. |
| **L187 New Theorem 2.2 (Private-Leaf Expansion Bound)** | **100% AIRTIGHT** | Depends only on Theorem 3.B (unaffected by Catch #0). Holds for arbitrary digons, sinks, disconnected digraphs, and both parities, including the exact $+\mathbf{1}[v \in \bigcup_{s \in S_{\mathrm{init}}(v)} L(s)]$ term. |
| **L187 Repaired Theorem 2.A** ($\delta^+(D) \ge 3$ for 100% of general mixed even-$n$ oriented $\Delta^+ \le 6$, zero SF assumption) | **CONFIRMED TRUE — NOW PROVED 100% UNCONDITIONALLY** | L187's proof used unmodified Thm 1.1+ (Catch #0). Re-proved here **100% unconditionally** via Repaired Thm 1.1+ + $M_{\mathrm{split}}$-isolation (1,541 configs exhaustively killed in Suite 3). |
| **NEW Unconditional Odd-$n$ Oriented SF $\Delta^+ \le 6$ Arc Exclusions** | **100% UNCONDITIONAL** | Proved **$\delta^+(D) \ge 2$**, **No $2 \to 2$ arcs**, and **No $2 \to 3$ arcs** unconditionally via Repaired Thm 1.1+ (every out-neighbor of a $d^+=2$ vertex has $d^+(w_i) \ge 4$; 328 configs exhaustively killed in Suite 3). |
| **L187 New Theorem 2.3 (Even-$n$ $d^+(v)=3$: 51 $\to$ 18) & NEW Theorem 4.1 (18 $\to$ 10)** | **CONDITIONAL ON $M_{\mathrm{split}}$-FREE / UNMODIFIED THM 1.1+** | L187's 51 $\to$ 18 ($S \ge 13$) audit passes under unmodified Thm 1.1+, but inherits Catch #0 (under unconditional Repaired Thm 1.1+, $S$ can drop to $6$). Under unmodified Thm 1.1+, our new **2-Step Non-Home $\Delta_{\mathrm{free}}$-Saturation Lemma** kills all 8/18 tuples at $S \in \{13, 14\} \implies$ **10 surviving tuples** ($S \in \{15 \dots 18\}$, $\min \ell(w_i) \ge 4$, zero $3 \to 3$ arcs). |
| **L187 New Theorem 3.A (Odd-$n$ $d^+(v)=2$: 19 $\to$ 9) & NEW Theorem 5.1 (9 $\to$ 7)** | **CONDITIONAL ON $M_{\mathrm{split}}$-FREE / UNMODIFIED THM 1.1+** | L187's 19 $\to$ 9 ($S \ge 9$) audit passes under unmodified Thm 1.1+, but inherits Catch #0 (under unconditional Repaired Thm 1.1+, $S$ can drop to $4$, though No $2 \to 2$ and No $2 \to 3$ remain unconditional). Under unmodified Thm 1.1+, 2-Step Non-Home Saturation kills both $S = 9$ tuples $\implies$ **7 surviving tuples** ($S \in \{10, 11, 12\}$). |

---

## 1. Preliminaries & Notation

Let $D = (V, A)$ be a finite loopless source-free digraph of order $n = |V|$, and set $e = \mathbf{1}[n \text{ is even}] \in \{0, 1\}$. We say $D$ is a **hereditary SQK minimum counterexample (min-CE)** if:
1. $D$ has no independent out-quasi-kernel (QK) $Q$ with $2|Q| \le n$ (equivalently, every independent QK $Q$ of $D$ satisfies $2|Q| \ge n + 1 + e$), and
2. Every proper non-empty source-free induced subdigraph $H \subsetneq D$ has an independent QK $Q_H$ with $2|Q_H| \le |V(H)|$.

For any vertex $x \in V(D)$:
- $N^+[x] = \{x\} \cup N^+(x)$, $|N^+[x]| = d^+(x) + 1$.
- $S_{\mathrm{init}}(x) = \{z \in V(D) \setminus N^+[x] : N^-(z) \subseteq N^+[x]\}$. Since $D$ is source-free and $z \notin N^+[x]$, every $z \in S_{\mathrm{init}}(x)$ satisfies $\emptyset \ne N^-(z) \subseteq N^+(x)$.
- $U(x) = \{z \in V(D) \setminus (N^+[x] \cup S_{\mathrm{init}}(x)) : N^-(z) \subseteq N^+[x] \cup S_{\mathrm{init}}(x)\}$.
- $L(w) = \{z \in V(D) : N^-(z) = \{w\}\}$ and $\ell(w) = |L(w)|$.
- For $v \in V(D)$ and $w \in N^+(v)$, define $a_w = |N^+(w) \cap N^+[v]|$, $c_w = |N^+(w) \cap S_{\ge 2}(v)|$, and $e_{\mathrm{ext}}(w) = |N^+(w) \setminus (N^+[v] \cup S_{\mathrm{init}}(v))|$. Here $S_1(v) = \{s \in S_{\mathrm{init}}(v) : |N^-(s)| = 1\}$ and $S_{\ge 2}(v) = S_{\mathrm{init}}(v) \setminus S_1(v)$. On an oriented digraph, $d^+(w) = \ell(w) + c_w + a_w + e_{\mathrm{ext}}(w)$.

### Theorem 3.B (Airtight Foundation — Arbitrary Digons, Sinks, Parity)
For any hereditary SQK min-CE $D$ and any $x \in V(D)$ with $d^+(x) \ge 1$:
```math
|S_{\mathrm{init}}(x)| \ge d^+(x) + 2 + e + |U(x)|.
```
*Proof.* Form $H = D - N^+[x]$ (whose sources are $S_{\mathrm{init}}(x)$).
1. **Phase 1 ($S_{\mathrm{init}}$-first peeling):** While some $s \in S_{\mathrm{init}}(x) \cap H$ has $N^+_H(s) \ne \emptyset$, put $s \in Q_1$, put $N^+_H(s)$ into $P_1$, and delete $\{s\} \cup N^+_H(s)$ from $H$. No vertex of $S_{\mathrm{init}}(x)$ can be deleted into $P_1$ (its in-neighbors lie in $N^+(x)$), so when Phase 1 ends, $S_{\mathrm{rem}} = S_{\mathrm{init}}(x) \cap H$ is isolated in $H$, and every $u \in U(x)$ was deleted into $P_1$ (otherwise an in-neighbor $s \in S_{\mathrm{init}}(x)$ of $u$ would lie in $S_{\mathrm{rem}}$ with $s \to u \in H$). Thus $U(x) \subseteq P_1$. Remove $S_{\mathrm{rem}}$ from $H$.
2. **Phase 2 (greedy source-peeling):** While $H$ has a source $y$: if $N^+_H(y) \ne \emptyset$, add $y$ to $Q_2$, $N^+_H(y)$ to $P_2$, and delete $\{y\} \cup N^+_H(y)$; otherwise add $y$ to $Z$ and delete $y$. Every $z \in Z$ has no in-neighbor in $Q_1 \cup Q_2 \cup S_{\mathrm{rem}} \cup Z \cup R_{\mathrm{sf}}$ and $N^-(z) \not\subseteq N^+[x]$, so $z$ has an in-neighbor in $P_1 \cup P_2$ and is covered at distance $\le 2$ by $Q_1 \cup Q_2$.
3. Let $Q_R$ be an independent QK of the remaining source-free subdigraph $R_{\mathrm{sf}}$ with $2|Q_R| \le |R_{\mathrm{sf}}|$, and set $Q_{\mathrm{base}} = Q_1 \cup Q_2 \cup Q_R$ (independent, covering $V(D) \setminus (N^+[x] \cup S_{\mathrm{rem}})$).
   - If no arc goes from $Q_{\mathrm{base}}$ to $x$, then $Q = Q_{\mathrm{base}} \cup \{x\}$ is an independent QK of $D$ with $2|Q| \le n + 2 - |N^+[x]| = n + 1 - d^+(x) \le n$, contradiction.
   - Otherwise $Q = Q_{\mathrm{base}} \cup S_{\mathrm{rem}}$ is an independent QK of $D$, so
     $$1 + e \le 2|Q| - n \le (|Q_1| + |S_{\mathrm{rem}}|) - |P_1| - |N^+[x]| \le |S_{\mathrm{init}}(x)| - |U(x)| - d^+(x) - 1,$$
     yielding $|S_{\mathrm{init}}(x)| \ge d^+(x) + 2 + e + |U(x)|$. $\square$

Note also that on **even $n$**, $\delta^+(D) \ge 1$ holds unconditionally (arbitrary digons, disconnected allowed): if $d^+(v) = 0$, $D - \{v\}$ has an independent QK $Q'$ with $2|Q'| \le n - 1 \implies 2|Q'| \le n - 2$, and either $Q'$ (if some $q \in Q'$ has $q \to v$) or $Q' \cup \{v\}$ is an independent QK of $D$ of size $\le n/2$.

---

## 2. Target 1 — Independent Audit of Lane 187 & Catch #0

### 2.1 Catch #0: The $M_{\mathrm{split}}(v, s_1)$ Gap in Super-Sharpened Theorem 1.1+

Lane 185 (audited as airtight in Lane 187) stated **Super-Sharpened Theorem 1.1+**:
```math
|S_{\mathrm{init}}(v)| \ge 2 d^+(s_1) + 3 + 2e + \Delta_{\mathrm{free}}(v, s_1) + |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|,
```
where $\Delta_{\mathrm{free}}(v, s_1) = |N^+[v] \setminus (N^+[s_1] \cup S_{\mathrm{init}}(s_1))|$, proved by forming $X = N^+[v] \cup N^+[s_1] \cup S_{\mathrm{init}}(s_1)$ and running greedy source-peeling on $R^{(2)} = D - X$ to obtain $(Q_{\mathrm{peel}}, P_{\mathrm{peel}}, Z, R_{\mathrm{sf}})$ and $Q_B = \{s_1\} \cup Q_{\mathrm{peel}} \cup Q_R$.

**The Gap:** Let $Z_{\mathrm{uncov}} = \{z \in Z : N^-(z) \cap (P_{\mathrm{peel}} \cup N^+[s_1]) = \emptyset\}$. Every $z \in Z_{\mathrm{uncov}}$ satisfies:
```math
z \in R^{(2)} \qquad \text{and} \qquad N^-(z) \subseteq F \cup T,
```
where $F = N^+(v) \setminus (N^+[s_1] \cup S_{\mathrm{init}}(s_1))$ and $T = S_{\mathrm{init}}(s_1) \setminus N^+[v]$.
- In **Case 1** (no arc from $Q_B \cup I_{\mathrm{bad},1}$ to $v$, where $I_{\mathrm{bad},1} = \{z \in Z_{\mathrm{uncov}} : N^-(z) \subseteq T\} \subseteq U(s_1) \cap R^{(2)}$), putting $v$ into $Q = Q_B \cup \{v\} \cup I_{\mathrm{bad},1}$ covers every $z \in Z_{\mathrm{uncov}} \setminus I_{\mathrm{bad},1}$ at distance 2 via its in-neighbor in $F \subseteq N^+(v)$, yielding $2|Q| - n \le 1 - 2d^+(s_1) - e - \Delta_{\mathrm{free}}(v, s_1) \le -1 < 0$. Thus **Case 1 is unconditionally impossible**.
- In **Case 2** (some $q \in Q_B \cup I_{\mathrm{bad},1}$ has $q \to v$), $v$ is NOT placed in $Q$; instead $Q = Q_B \cup Z_{\mathrm{uncov}}$. Here $Z_{\mathrm{uncov}}$ partitions into **THREE** disjoint sets, not two:
  1. $Z_{\mathrm{uncov}} \cap S_{\mathrm{init}}(v) \subseteq S_{\mathrm{init}}(v) \setminus (\{s_1\} \cup (S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)))$,
  2. $Z_{\mathrm{uncov}} \cap U(s_1) = I_{\mathrm{bad},1}$,
  3. **$Z_{\mathrm{uncov}} \cap M_{\mathrm{split}}(v, s_1)$**, where
     ```math
     M_{\mathrm{split}}(v, s_1) = \{x \in R^{(2)} : N^-(x) \subseteq F \cup T,\; N^-(x) \cap F \ne \emptyset,\; N^-(x) \cap T \ne \emptyset\}.
     ```
  A vertex $x \in M_{\mathrm{split}}(v, s_1)$ is in NEITHER $S_{\mathrm{init}}(v)$ (it has an in-neighbor in $T \subseteq V(D) \setminus N^+[v]$) NOR $U(s_1)$ (it has an in-neighbor in $F \subseteq V(D) \setminus (N^+[s_1] \cup S_{\mathrm{init}}(s_1))$), yet is at distance $\ge 3$ from $Q_B$ when isolated in $R^{(2)}$.

**Exact Refutation Witnesses (Suite 1 of `verify_all.py`):**
Both witnesses are even-$n$, oriented, source-free, sink-free, $\Delta^+(D) = 6$, satisfy Theorem 3.B at both $v$ and $s_1$, violate unmodified Theorem 1.1+, and have a unique independent QK extending $Q_R$ whose size strictly exceeds $n/2$:
1. **30-vertex witness ($s_1 \not\to v$):** $d^+(v)=3$, $|S_{\mathrm{init}}(v)|=6$, $|U(v)|=0$, $d^+(s_1)=2$, $|S_{\mathrm{init}}(s_1)|=5$, $|U(s_1)|=0$, $|M_{\mathrm{split}}(v,s_1)|=9$ (all isolated in $R^{(2)}$), $R_{\mathrm{sf}} \cong C_4$, $Q_R = \{y_2, y_4\}$. Unmodified RHS $= 2(2)+5+4+0 = 13 > 6 = |S_{\mathrm{init}}(v)|$, yet the unique independent QK of $D$ extending $Q_R$ is $Q_{\mathrm{full}} = Q_R \cup \{s_1\} \cup S' \cup M_{\mathrm{split}}$ of size **$17 > 15 = n/2$**.
2. **28-vertex witness ($s_1 \to v$):** $d^+(v)=3$, $|S_{\mathrm{init}}(v)|=6$, $|U(v)|=0$, $d^+(s_1)=2$, $|S_{\mathrm{init}}(s_1)|=5$, $|U(s_1)|=0$, $|M_{\mathrm{split}}(v,s_1)|=9$ (all isolated in $R^{(2)}$), $R_{\mathrm{sf}} \cong C_3$, $Q_R = \{y_2\}$. Unmodified RHS $= 2(2)+5+3+0 = 12 > 6 = |S_{\mathrm{init}}(v)|$, yet the unique independent QK of $D$ extending $Q_R$ is $Q_{\mathrm{full}} = Q_R \cup \{s_1\} \cup S' \cup M_{\mathrm{split}}$ of size **$16 > 14 = n/2$**.

### 2.2 Repaired Super-Sharpened Theorem 1.1+ & No-$v$-in-$S_{\mathrm{init}}(s_1)$ Lemma (Unconditional)

**Theorem 1.1+ (Repaired, Universal).** *Let $D$ be a hereditary SQK min-CE (arbitrary digons, sinks, disconnected allowed, parity $e = \mathbf{1}[n \text{ even}]$), $v \in V(D)$ with $d^+(v) \ge 1$, and $s_1 \in S_{\mathrm{init}}(v)$ with $d^+(s_1) \ge 1$. Under $M_{\mathrm{split}}$-first greedy source-peeling on $R^{(2)} = D - (N^+[v] \cup N^+[s_1] \cup S_{\mathrm{init}}(s_1))$:*
1. (**No-$v$-in-$S_{\mathrm{init}}(s_1)$ Lemma**) $v \notin S_{\mathrm{init}}(s_1)$.
2. (**Repaired Bound**)
```math
|S_{\mathrm{init}}(v)| + |Z_{\mathrm{uncov}} \cap M_{\mathrm{split}}(v, s_1)| \ge 2 d^+(s_1) + 3 + 2e + \Delta_{\mathrm{free}}(v, s_1) + |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|.
```
3. (**Out-Neighbor External-Arc Bound**) Since every $x \in M_{\mathrm{split}}(v, s_1)$ has an in-neighbor in $F = N^+(v) \setminus (N^+[s_1] \cup S_{\mathrm{init}}(s_1))$ and lies outside $N^+[v] \cup S_{\mathrm{init}}(v)$,
```math
|Z_{\mathrm{uncov}} \cap M_{\mathrm{split}}(v, s_1)| \le |M_{\mathrm{split}}(v, s_1)| \le \sum_{w \in F} e_{\mathrm{ext}}(w).
```
In particular, on an oriented digraph with $\Delta^+(D) \le \Delta$,
```math
|S_{\mathrm{init}}(v)| + |Z_{\mathrm{uncov}} \cap M_{\mathrm{split}}(v, s_1)| \le \sum_{w \in N^+(v)} d^+(w) - |S_{\ge 2}(v)| - \sum_{w \in N^+(v)} a_w \le \Delta \cdot d^+(v) - |S_{\ge 2}(v)| - \sum_{w \in N^+(v)} a_w.
```

*Proof.*
- For (1): If $v \in S_{\mathrm{init}}(s_1)$, then $N^-(v) \subseteq N^+(s_1) \subseteq X$, which is disjoint from $\{s_1\} \cup R^{(2)} \supseteq Q_B \cup I_{\mathrm{bad},1}$. Hence no arc goes from $Q_B \cup I_{\mathrm{bad},1}$ to $v$, forcing Case 1, which is impossible.
- For (2): Case 2 must hold, so $Q = Q_B \cup Z_{\mathrm{uncov}}$ satisfies $2|Q| - n \ge 1 + e$. Substituting $|X| = d^+(s_1) + 1 + |S_{\mathrm{init}}(s_1)| + \Delta_{\mathrm{free}}(v, s_1)$, $|Z_{\mathrm{uncov}}| \le (|S_{\mathrm{init}}(v)| - 1 - |S_{\mathrm{init}}(s_1) \cap S_{\mathrm{init}}(v)|) + |U(s_1)| + |Z_{\mathrm{uncov}} \cap M_{\mathrm{split}}(v, s_1)|$, and Theorem 3.B at $s_1$ ($|S_{\mathrm{init}}(s_1)| - |U(s_1)| \ge d^+(s_1) + 2 + e$) gives (2).
- For (3): Immediate from the definitions of $M_{\mathrm{split}}(v, s_1)$ and $e_{\mathrm{ext}}(w)$. $\square$

Verified constructively on 1,500 random and adversarial digraphs with digons and sinks (`verify_all.py` Suite 1: 1,435 Theorem 3.B lifts, 909 Repaired Theorem 1.1+ lifts, 159 with $M_{\mathrm{split}} \ne \emptyset$, 280 with $v \in S_{\mathrm{init}}(s_1)$, 7,906 digons, 909 sinks, 0 failures).

### 2.3 Audit of Lane 187 New Lemma 2.1 & New Theorem 2.2

**New Lemma 2.1 (Nuclear Leaf-Cascade — Universal, with Digon Edge-Case Refinement).**
*For any finite loopless digraph $D$, $v \in V(D)$, $w_j \in N^+(v)$, and $s \in S_{\mathrm{init}}(v)$ with $s \to w_j$:*
```math
L(w_j) \setminus \{v, s\} \subseteq S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v).
```
*If $D$ is oriented, $v \notin L(w_j)$ automatically, so $L(w_j) \setminus \{s\} \subseteq S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v)$ (and since $s \to w_j \implies w_j \not\to s$, $s \notin L(w_j)$ as well, giving $L(w_j) \subseteq S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v)$).*

*Proof.* Let $z \in L(w_j) \setminus \{v, s\}$, so $N^-(z) = \{w_j\}$. Since $v \ne w_j$ (loopless), $v \not\to z$, so $z \notin N^+[v]$ and $N^-(z) = \{w_j\} \subseteq N^+(v) \implies z \in S_{\mathrm{init}}(v)$. Since $s \in S_{\mathrm{init}}(v)$, $s \ne w_j$, so $s \not\to z$, hence $z \notin N^+[s]$ and $N^-(z) = \{w_j\} \subseteq N^+(s) \implies z \in S_{\mathrm{init}}(s)$. On digons, $v \in L(w_j)$ can occur (3-vertex witness $v \leftrightarrow w \leftrightarrow s$ in Suite 2), so excluding $v$ is necessary on general digraphs. $\square$

**New Theorem 2.2 (Private-Leaf Expansion Bound — Universal, 100% Airtight).**
*For any hereditary SQK min-CE $D$ (arbitrary digons, sinks, disconnected allowed, parity $e$) and any $v \in V(D)$ with $d^+(v) \ge 1$:*
```math
\sum_{s \in S_{\mathrm{init}}(v)} \ell(s) \le |S_{\mathrm{init}}(v)| - d^+(v) - 2 - e + \mathbf{1}\!\left[v \in \bigcup_{s \in S_{\mathrm{init}}(v)} L(s)\right].
```
*Proof.* For each $s \in S_{\mathrm{init}}(v)$ and $x \in L(s) \setminus \{v\}$, we have $N^-(x) = \{s\}$. Since $s \notin N^+[v]$, we have $x \notin N^+(v)$ (else $v = s$) and $x \notin S_{\mathrm{init}}(v)$ (else $s \in N^+(v)$), so $x \in U(v)$. The sets $L(s)$ are pairwise disjoint (each vertex has at most one unique in-neighbor), so $\sum_{s \in S_{\mathrm{init}}(v)} \ell(s) - \mathbf{1}[v \in \bigcup_{s \in S_{\mathrm{init}}(v)} L(s)] \le |U(v)| \le |S_{\mathrm{init}}(v)| - d^+(v) - 2 - e$ by Theorem 3.B. $\square$

Both verified in Suite 2 of `verify_all.py` (602 Lemma 2.1 checks + 3v digon witness with 5 digon hits; 1,088 Theorem 2.2 checks with 284 hits of $v \in \bigcup L(s)$; 0 failures).

### 2.4 Unconditional Proof of Repaired Theorem 2.A ($\delta^+(D) \ge 3$ on Even-$n$ Oriented $\Delta^+ \le 6$)

Lane 187's Repaired Theorem 2.A (fixing Lane 185's Catch #1 via $a_{i, 3-i} + e_{\mathrm{ext}}(w_i) \ge 1$) relied on unmodified Theorem 1.1+. We now prove it **100% unconditionally** via Repaired Theorem 1.1+ + $M_{\mathrm{split}}$-isolation!

**Theorem 2.A (Unconditional Repaired).** *Every hereditary SQK min-CE $D$ that is even-order, oriented, and satisfies $\Delta^+(D) \le 6$ (zero sink-free assumption, arbitrary mixed $W_1 / W_{\ge 2}$) has $\delta^+(D) \ge 3$.*

*Proof.*
1. **$\delta^+(D) \ge 1$:** Automatic on even $n$.
2. **$\delta^+(D) \ge 2$:** If $d^+(v) = 1$ with $N^+(v) = \{w_1\}$, pick $s \in S_{\mathrm{init}}(v)$ (non-empty by Thm 3.B: $|S_{\mathrm{init}}(v)| \ge 4$). By Repaired Thm 1.1+, $2 d^+(s) + 5 \le |S_{\mathrm{init}}(v)| + |M_{\mathrm{split}}(v, s)| \le d^+(w_1) \le 6 \implies d^+(s) = 0$, contradicting $\delta^+(D) \ge 1$.
3. **No $2 \to 2$ arcs:** If $x \to y$ with $d^+(x) = d^+(y) = 2$, pick $t \in S_{\mathrm{init}}(x)$ ($|S_{\mathrm{init}}(x)| \ge 5$). By Repaired Thm 1.1+ at $(x, t)$, $9 \le 2 d^+(t) + 5 \le |S_{\mathrm{init}}(x)| + |M_{\mathrm{split}}(x, t)| \le d^+(y) + 6 = 8$, contradiction.
4. Suppose $d^+(v) = 2$ with $N^+(v) = \{w_1, w_2\}$, $S = |S_{\mathrm{init}}(v)| \ge 5$, $S_2 = |S_{\ge 2}(v)|$, $a = a_{12} + a_{21} \in \{0, 1\}$. For every $s \in S_{\mathrm{init}}(v)$, Repaired Thm 1.1+ gives $2 d^+(s) + 5 \le S + |M_{\mathrm{split}}(v, s)| \le d^+(w_1) + d^+(w_2) - S_2 - a \le 12 - S_2 - a$, so $d^+(s) \in \{2, 3\}$.
   - **Claim A ($w_1, w_2 \notin S_{\mathrm{init}}(s)$):** If $w_i \in S_{\mathrm{init}}(s)$, then $v \to w_i \implies s \to v$. Repaired Thm 1.1+ at $(s, w_i)$ gives $2 d^+(w_i) + 5 \le d^+(v) + 6(d^+(s) - 1) = 2 + 6(d^+(s) - 1)$. If $d^+(s) = 2$, this forces $d^+(w_i) \le 1$, impossible. If $d^+(s) = 3$, this forces $d^+(w_i) \le 4$, whence $S + |M_{\mathrm{split}}(v, s)| \le 4 + 6 = 10 < 11 = 2(3) + 5$, contradiction.
   - **Claim B ($d^+(s) = 2$ for all $s \in S_{\mathrm{init}}(v)$):** Suppose $d^+(s) = 3$, wlog $w_1 \to s$. Since $D$ is oriented and $w_1 \notin S_{\mathrm{init}}(s)$, $w_1 \in F$, so $\Delta_{\mathrm{free}}(v, s) \ge 1$. Then $12 \ge 11 + \Delta_{\mathrm{free}}(v, s) + |S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v)| \ge 12$, forcing $\Delta_{\mathrm{free}}(v, s) = 1$, $S_2 = 0$, $a = 0$, and $s \to w_2$. Then $F = \{w_1\}$, so $|M_{\mathrm{split}}(v, s)| \le e_{\mathrm{ext}}(w_1)$, and Nuclear Leaf-Cascade gives $\ell_2 \le |S_{\mathrm{init}}(s) \cap S_{\mathrm{init}}(v)|$, whence $(\ell_1 + \ell_2) + e_{\mathrm{ext}}(w_1) \ge 12 + \ell_2 \implies \ell_1 + e_{\mathrm{ext}}(w_1) \ge 12 > 6$, contradiction.
   - **Claim C ($s \not\to v, w_1, w_2$ for all $s \in S_{\mathrm{init}}(v)$):** $s \not\to v$ by Step 3 (No $2 \to 2$ arcs). If $w_1 \to s$ and $s \to w_2$, then $s \notin L(w_2)$, $F = \{w_1\}$, $\Delta_{\mathrm{free}}(v, s) \ge 2$ (using No-$v$-in-$S_{\mathrm{init}}$), and Nuclear Leaf-Cascade gives $(\ell_1 + \ell_2 + S_2) + e_{\mathrm{ext}}(w_1) \ge 9 + 2 + \ell_2 \implies \ell_1 + S_2 + e_{\mathrm{ext}}(w_1) \ge 11 > 6$, contradiction.
   - **Claim D ($M_{\mathrm{split}}$-isolation finish):** For every $s \in S_{\mathrm{init}}(v)$, $\Delta_{\mathrm{free}}(v, s) = 3$, so
     $$12 - S_2 - a \ge S + e_1 + e_2 \ge S + |Z_{\mathrm{uncov}} \cap M_{\mathrm{split}}(v, s)| \ge 9 + 3 = 12.$$
     Equality forces $S_2 = 0$, $a = 0$, $d^+(w_1) = d^+(w_2) = 6$, $E_{\mathrm{ext}}(w_1) \cap E_{\mathrm{ext}}(w_2) = \emptyset$, and for every $s \in S_{\mathrm{init}}(v)$, every $x \in E_{\mathrm{ext}}(w_1) \cup E_{\mathrm{ext}}(w_2)$ lies in $Z_{\mathrm{uncov}} \cap M_{\mathrm{split}}(v, s)$—hence is **isolated in $R^{(2)}(v, s)$** (otherwise $M_{\mathrm{split}}$-first peeling puts $x$ into $Q_{\mathrm{peel}}$ instead of $Z_{\mathrm{uncov}}$, dropping the LHS to $\le 11 < 12$!).
     - If $\ell_2 = 0$, then $S = \ell_1 \in \{5, 6\}$, $e_1 = 6 - \ell_1 \in \{0, 1\}$, and $|U(v)| \le S - 5$, so $|S_{\mathrm{init}}(w_1)| \le |U(v)| + 6 e_1 \le 6 < 9$, contradicting Thm 3.B at $w_1$ ($|S_{\mathrm{init}}(w_1)| \ge 9$).
     - If $\ell_2 \ge 1$, pick $s_2 \in L(w_2)$. Every $x \in E_{\mathrm{ext}}(w_1)$ is isolated in $R^{(2)}(v, s_2)$, so $N^+(x) \subseteq N^+[v] \cup N^+[s_2] \cup S_{\mathrm{init}}(s_2)$. Since $x \notin N^+(s_2) \cup N^+(v)$ and $w_1 \to x$, we get $N^+(x) \subseteq \{v, w_2\} \cup N^+(s_2)$. Any $y \in S_{\mathrm{init}}(w_1)$ with an in-neighbor $x \in E_{\mathrm{ext}}(w_1)$ satisfies $y \ne w_2$ (as $v \to w_2$, $v \notin N^+(w_1)$) and $y \notin N^+(s_2)$ (as $s_2 \notin N^+(w_1)$), so $y = v$ is the unique such possibility. Every other $y \in S_{\mathrm{init}}(w_1)$ has $N^-(y) \subseteq L(w_1) \subseteq S_{\mathrm{init}}(v)$ and lies in $U(v)$. Thus $9 \le |S_{\mathrm{init}}(w_1)| \le |U(v)| + 1 \implies |U(v)| \ge 8 \implies S \ge 5 + 8 = 13 > 12$, contradiction. $\square$

### 2.5 Unconditional Odd-$n$ Oriented SF $\Delta^+ \le 6$ Arc Exclusions

**Theorem 3.U (Unconditional Odd-$n$ SF $\delta^+ \ge 2$, No $2 \to 2$, No $2 \to 3$).** *Every hereditary SQK min-CE $D$ that is odd-order, oriented, sink-free (SF), and satisfies $\Delta^+(D) \le 6$ has:*
1. $\delta^+(D) \ge 2$,
2. **No $2 \to 2$ arcs** ($d^+(x) = d^+(y) = 2 \implies x \not\to y$), and
3. **No $2 \to 3$ arcs** ($d^+(x) = 2, d^+(y) = 3 \implies x \not\to y$). Thus every out-neighbor $w_i$ of a $d^+(v) = 2$ vertex has $d^+(w_i) \ge 4$.

*Proof.*
1. If $d^+(v) = 1$ ($N^+(v) = \{w_1\}$), pick $s \in S_{\mathrm{init}}(v)$ ($|S_{\mathrm{init}}(v)| \ge 3$). Repaired Thm 1.1+ gives $2 d^+(s) + 3 + \Delta_{\mathrm{free}}(v, s) \le d^+(w_1) \le 6$. Since $\delta^+(D) \ge 1$ (SF), $d^+(s) = 1$ and $\Delta_{\mathrm{free}}(v, s) \le 1$. If $w_1 \in S_{\mathrm{init}}(s)$, then $s \to v$ and $2 d^+(w_1) + 3 \le d^+(v) = 1$, impossible; hence $w_1 \in F$, $\Delta_{\mathrm{free}} = 1$, forcing $s \to v$ and $N^+(s) = \{v\}$. Then $|S_{\mathrm{init}}(s)| \le d^+(v) = 1 < 3$, contradicting Thm 3.B at $s$.
2. Suppose $x \to y$ with $d^+(x) = d^+(y) = 2$, $N^+(x) = \{y, u\}$. For every $t \in S_{\mathrm{init}}(x)$, Repaired Thm 1.1+ gives $7 + \Delta_{\mathrm{free}}(x, t) \le 2 d^+(t) + 3 + \Delta_{\mathrm{free}}(x, t) \le d^+(y) + d^+(u) \le 8$, so $d^+(t) = 2$ and $\Delta_{\mathrm{free}}(x, t) \le 1$. Neither $t \to u$ nor $t \to y$ can occur (Nuclear Leaf-Cascade cancels $\ell$ and forces $d^+ \ge 8 > 6$), nor $u \in S_{\mathrm{init}}(t)$ (at $(t, u)$: $2 d^+(u) + 3 \le 8 \implies d^+(u) \le 2 \implies d^+(y) + d^+(u) \le 4 < 7$). The only remaining way to achieve $\Delta_{\mathrm{free}}(x, t) = 1$ is $t \to x$ and $y \in S_{\mathrm{init}}(t)$, with equality $8 = 8$ forcing $\ell(y) = d^+(y) = 2$ (so $N^+(y) = L(y) = \{t, t'\}$ with $d^+(t) = d^+(t') = 2$). Picking any $s \in S_{\mathrm{init}}(y)$ ($|S_{\mathrm{init}}(y)| \ge 4$), Repaired Thm 1.1+ at $(y, s)$ gives $7 \le 2 d^+(s) + 3 \le d^+(t) + d^+(t') = 4$, contradiction.
3. Suppose $x \to y$ with $d^+(x) = 2, d^+(y) = 3$, $N^+(x) = \{y, u\}$. For any $t \in S_{\mathrm{init}}(x)$, $2 d^+(t) + 3 + \Delta_{\mathrm{free}}(x, t) \le 3 + 6 = 9 \implies d^+(t) \in \{2, 3\}$.
   - If $d^+(t) = 2$: $t \not\to x$ by (2), so $x \in F$ and $y, u \notin S_{\mathrm{init}}(t)$. Neither $t \to y$ nor $t \to u$ can occur (Nuclear Leaf-Cascade forces $d^+ \ge 9 > 6$), so $\Delta_{\mathrm{free}}(x, t) = 3$ and $7 + 3 = 10 > 9$, contradiction.
   - If $d^+(t) = 3$: $2(3) + 3 = 9$ forces $\Delta_{\mathrm{free}}(x, t) = 0$ and $|S_{\mathrm{init}}(t) \cap S_{\mathrm{init}}(x)| = 0$, hence $t \to x$ (by No-$v$-in-$S_{\mathrm{init}}$) and $y, u \in N^+[t] \cup S_{\mathrm{init}}(t)$. Neither $t \to y$ nor $t \to u$ is possible (else $F = \emptyset \implies |M_{\mathrm{split}}| = 0$ and Nuclear Leaf-Cascade forces $\ell = 0 \implies S \le 6 < 9$). Thus $y, u \in S_{\mathrm{init}}(t)$, $F = \emptyset$, $S \ge 9 \implies d^+(u) = 6$. Applying Repaired Thm 1.1+ at $(t, u)$ gives $15 = 2(6) + 3 \le d^+(x) + 6(2) = 14$, contradiction. $\square$

---

## 3. Target 2 & Target 3 — Tuple Audits & New Sharpenings (Conditional on Unmodified Theorem 1.1+)

**Honest Scope Note:** Because of Catch #0, Lane 187's Theorem 2.3 (even-$n$ $d^+(v)=3$: $|S_{\mathrm{init}}(v)| \ge 13$, 51 $\to$ 18) and Theorem 3.A (odd-$n$ $d^+(v)=2$: $|S_{\mathrm{init}}(v)| \ge 9$, 19 $\to$ 9) are **conditional on unmodified Theorem 1.1+** (i.e., the $M_{\mathrm{split}}$-free regime where $|Z_{\mathrm{uncov}} \cap M_{\mathrm{split}}(v, s_1)| = 0$). Under unconditional Repaired Theorem 1.1+ alone, $S = |S_{\mathrm{init}}(v)|$ can be as small as $6$ (even-$n$ $d^+=3$) or $4$ (odd-$n$ $d^+=2$). Below we audit Lane 187's exact tuple eliminations in this regime and prove our new **2-Step Non-Home $\Delta_{\mathrm{free}}$-Saturation Lemma**, which sharpens both regimes further.

### 3.1 New Lemma 4.0 (2-Step Non-Home $\Delta_{\mathrm{free}}$-Saturation Lemma, Conditional on Unmodified Thm 1.1+)

*Let $D$ be an oriented $\Delta^+(D) \le 6$ hereditary SQK min-CE satisfying unmodified Theorem 1.1+, $v \in V(D)$ with $d^+(v) = d_v$, $s \in L(w_h) \subseteq S_{\mathrm{init}}(v)$ with $d^+(s) = d_s$, and $w_k \in N^+(v)$ ($k \ne h$) a **non-home** out-neighbor of $v$. If $w_k \in S_{\mathrm{init}}(s)$, then:*
1. $s \to v$ and $|S_{\mathrm{init}}(s)| \le d_v + 6(d_s - 1)$.
2. **Base bound:** $\Delta_{\mathrm{free}}(s, w_k) \ge 2$, so $|S_{\mathrm{init}}(s)| \ge \mathrm{lb}_0 := 2 d^+(w_k) + 3 + 2e + 2$.
3. **Iterative saturation:** Whenever $|S_{\mathrm{init}}(s)| \ge \mathrm{lb}$ and $\mathrm{lb} > d_v + 6(d_s - 2)$, every $u_r \in N^+(s) \setminus \{v\}$ satisfies $\ell(u_r) \ge \mathrm{lb} - d_v - 6(d_s - 2) \ge 1$ and contributes at least $+1$ to $\Delta_{\mathrm{free}}(s, w_k) + |S_{\mathrm{init}}(w_k) \cap S_{\mathrm{init}}(s)|$, upgrading the lower bound to
```math
|S_{\mathrm{init}}(s)| \ge 2 d^+(w_k) + 3 + 2e + 2 + (d_s - 1).
```

*Proof.*
1. Since $v \to w_k$ and $N^-(w_k) \subseteq N^+(s)$, we have $s \to v$, so $N^+(s) = \{v, u_1, \dots, u_{d_s - 1}\}$ and $|S_{\mathrm{init}}(s)| \le d_v + 6(d_s - 1)$.
2. At $(s, w_k)$:
   - $s \notin N^+[w_k]$ (since $s \in L(w_h)$ and $h \ne k \implies w_k \not\to s$) and $s \notin S_{\mathrm{init}}(w_k)$ (No-$v$-in-$S_{\mathrm{init}}$ Lemma), so $s$ is free ($+1$).
   - $v \notin N^+[w_k]$ (oriented, $v \to w_k$) and $v \notin S_{\mathrm{init}}(w_k)$ (since $s \to v$ and $w_k \not\to s$, so $N^-(v) \not\subseteq N^+(w_k)$), so $v$ is free ($+1$).
   Hence $\Delta_{\mathrm{free}}(s, w_k) \ge 2$.
3. Every $u_r \in N^+(s) \setminus \{v\}$ satisfies $u_r \notin S_{\mathrm{init}}(w_k)$ (since $s \to u_r$ and $w_k \not\to s$). Thus either $u_r \notin N^+[w_k] \cup S_{\mathrm{init}}(w_k)$ (contributing $+1$ to $\Delta_{\mathrm{free}}(s, w_k)$), or $w_k \to u_r$ (contributing $\ell(u_r) \ge \mathrm{lb} - d_v - 6(d_s - 2) \ge 1$ to $|S_{\mathrm{init}}(w_k) \cap S_{\mathrm{init}}(s)|$ via Nuclear Leaf-Cascade, since $w_k \notin L(u_r)$ on oriented digraphs). The sets $L(u_r)$ are pairwise disjoint, giving the upgraded lower bound. $\square$

### 3.2 Target 2 — Even-$n$ Oriented $\Delta^+ \le 6$, $d^+(v) = 3$ (51 $\to$ 18 $\to$ 10)

- **Audit of L187 Theorem 2.3 (51 $\to$ 18):** Exact integer enumeration in Suite 4 reproduces all **51** uncircular tuples $(S, \ell_1, \ell_2, \ell_3, S_2)$ ($S \in \{11 \dots 18\}$, with $a_i + e_i \ge 1 \implies \text{cap} = 5$ for $S \le 15$ and $\text{cap} = 6$ for $S \in \{16, 17, 18\}$), confirms all **33** tuples at $S \in \{11, 12\}$ are killed, and confirms the **18** surviving tuples at $S \in \{13 \dots 18\}$.
- **New Theorem 4.1 (8/18 Additional Eliminations $\implies$ 10 Surviving Tuples, $S \ge 15$, $\min \ell \ge 4$, Zero $3 \to 3$ Arcs):**
  Applying Lemma 4.0 together with L187 Thm 2.3 at $s$ (when $d^+(s) = 3$ and $s \to v$, $\ell(v) \ge 3$ forces $w_1, w_2, w_3 \in S_{\mathrm{init}}(s)$, whence at least one non-home $w_j$ has $d^+(w_j) \ge 4$, contradicting Lemma 4.0 since $2(4) + 5 + 2 + 2 = 17 > 15 = 3 + 12$) eliminates all **8** tuples at $S \in \{13, 14\}$:
  - Killed at $S = 13$ (6 tuples): `(13,5,5,3,0)`, `(13,5,4,4,0)`, `(13,5,4,3,1)`, `(13,5,3,3,2)`, `(13,4,4,4,1)`, `(13,4,4,3,2)`.
  - Killed at $S = 14$ (2 tuples): `(14,5,5,4,0)`, `(14,5,4,4,1)` (each has a leaf $s \in L(w_3)$ whose two non-home neighbors both have $d^+ = 6$, killed by Lemma 4.0 at $d^+(s) = 4$: $2(6) + 5 + 2 + 3 = 22 > 21 = 3 + 18$).
  - **10 surviving tuples ($S \in \{15 \dots 18\}$):** `(15,5,5,5,0)`, `(16,6,6,4,0)`, `(16,6,5,5,0)`, `(16,6,5,4,1)`, `(16,6,4,4,2)`, `(16,5,5,5,1)`, `(16,5,5,4,2)`, `(17,6,6,5,0)`, `(17,6,5,5,1)`, `(18,6,6,6,0)`.
  - **Corollary:** Every surviving tuple has $\min(\ell_1, \ell_2, \ell_3) \ge 4$, so every out-neighbor of a $d^+(v) = 3$ vertex has $d^+(w_i) \ge 4$ (**zero $3 \to 3$ arcs globally** in this regime).

### 3.3 Target 3 — Odd-$n$ Oriented SF $\Delta^+ \le 6$, $d^+(v) = 2$ (19 $\to$ 9 $\to$ 7)

- **Audit of L187 Theorem 3.A (19 $\to$ 9):** Exact enumeration in Suite 5 reproduces all **19** uncircular tuples $(S, \ell_1, \ell_2, S_2)$ ($S \in \{7 \dots 12\}$, $\text{cap} = 5$ for $S \le 9$, $\text{cap} = 6$ for $S \ge 10$), confirms all **10** tuples at $S \in \{7, 8\}$ are killed, and confirms the **9** surviving tuples at $S \in \{9 \dots 12\}$.
- **New Theorem 5.1 (2/9 Additional Eliminations $\implies$ 7 Surviving Tuples, $S \ge 10$):**
  Both $S = 9$ tuples—`(9,5,4,0)` and `(9,4,4,1)`—have a leaf $s \in L(w_2)$ whose non-home neighbor $w_1$ has $d^+(w_1) = 6$. By No $2 \to 2$ arcs, $d^+(s) = 2 \implies s \not\to v \implies \Delta_{\mathrm{free}} \ge 3$ (or $s \to w_1$ adds $\ell_1 \ge 4$), giving $\ge 10 > 9$; $d^+(s) = 3$ forces $\Delta_{\mathrm{free}} = 0$ and $w_1 \in S_{\mathrm{init}}(s)$, killed by Lemma 4.0 ($2(6) + 3 = 15 > 14 = 2 + 12$); $d^+(s) \ge 4$ gives $\ge 11 > 9$.
  - **7 surviving tuples ($S \in \{10, 11, 12\}$):** `(10,6,4,0)`, `(10,5,5,0)`, `(10,5,4,1)`, `(10,4,4,2)`, `(11,6,5,0)`, `(11,5,5,1)`, `(12,6,6,0)`.

---

## 4. Verification Receipt

Command: `python3 scratch/sqk-lane-audit-l187-and-even-d6-d3-kill/verify_all.py && git status --short`
- **Suite 1:** 30v ($s_1 \not\to v$, $\Delta^+ = 6$, min $|Q| = 17 > 15$) and 28v ($s_1 \to v$, $\Delta^+ = 6$, min $|Q| = 16 > 14$) Catch #0 witnesses verified; 1,500 constructive lifts (3B = 1,435, Repaired 1.1+ = 909, $M_{\mathrm{split}} > 0$ = 159, $v \in S_{\mathrm{init}}(s_1)$ = 280, digons = 7,906, sinks = 909; 0 failures).
- **Suite 2:** Lemma 2.1 (602 checks + 3v digon witness, 5 digon hits) & Theorem 2.2 (1,088 checks, 284 hits of $v \in \bigcup L(s)$; 0 failures).
- **Suite 3:** Unconditional Repaired Theorem 2.A (1,541 configs killed) & Unconditional Odd-$n$ No $2 \to 2$ / $2 \to 3$ (328 configs killed).
- **Suite 4:** Even-$n$ $d^+=3$ tuple audit & sharpening (51 $\to$ 18 $\to$ 10, $S \ge 15$, $\min \ell \ge 4$, zero $3 \to 3$ arcs).
- **Suite 5:** Odd-$n$ $d^+=2$ tuple audit & sharpening (19 $\to$ 9 $\to$ 7, $S \ge 10$, zero $2 \to 2$ & $2 \to 3$ arcs).
- **Exit code:** 0; `git status --short` shows only `?? scratch/`.
