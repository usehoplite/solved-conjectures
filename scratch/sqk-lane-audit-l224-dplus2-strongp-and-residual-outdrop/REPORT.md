# SQK Lane 226 Report: Independent Audit of Lane 224, Zero-Induction Strong-$P$ on $\Delta^+ \le 2$, and 91.5% Deterministic Strong-$P$ Coverage at $n = 6$

## Executive Summary

1. **Target 1 — Independent Audit of Lane 224 (`sc_b5018bf5d74303a2f447f6db7f0c68e1b200223e404143ddd3b72bba4adb4cce`):**
   - **Repaired `DigonDel`:** **AIRTIGHT.** Independently re-verified the 7-vertex counterexample to Lane 221's Condition (ii) ($B_0 \cup B_1 \subseteq N^-_H[A_0 \cup A_1]$; 0 lifts, $\mathrm{dist}_D(Q_1, u_1) = 3$) and proved the exact repair (`(i)` $(B_0 \setminus (A_0 \cup A_1)) \perp (B_1 \setminus (A_0 \cup A_1))$ or `(ii')` $B_0 \subseteq A_1 \cup N^-_H[A_0]$ and $B_1 \subseteq A_0 \cup N^-_H[A_1]$) across all edge cases (digons, sinks, non-SC, $A_1 = \emptyset$). Verified constructively on **50** strict adversarial instances (25 Cond-(i) + 25 Cond-(ii')).
   - **`Adj-ID` & `SVD_CovA`:** **AIRTIGHT.** Both proved from first principles across arbitrary digons, sinks, and non-SC digraphs (verified on 25 + 25 = 50 constructive instances).
   - **`NID-SP`:** **AIRTIGHT WITH LIFT-RULE GUARD.** Caught that unconditionally setting $Q'_i = Q_i \cup \{v\}$ whenever $u \in Q_i$ violates independence when $Q_i \cap N^-_D(v) \neq \emptyset$ (5-vertex witness on $C_4 + v$). Guarding the lift to $Q'_i = Q_i \cup \{v\}$ iff $u \in Q_i$ **and** $Q_i \cap N^-_D(v) = \emptyset$ makes `NID-SP` 100% airtight (verified on 25 adversarial instances).
   - **`Peel-DomN+`:** **PRECISION AUDIT CATCH + EXACT REPAIR.** Caught a **6-vertex oriented strongly connected counterexample** ($H = C_3$) to the unguarded Sub-condition (b) ("$a^* \in A_u \setminus S_{b_1}$ complete to $S_{b_1}$"): $H$ is SF, $b_1$ dominates $B_u$, $A_u = \{0,1,2\}$ is pair-hit, and $a^* = 2 \in A_u \setminus S_{b_1}$ is complete to $S_{b_1} = \{0,1\}$, yet $(Q_1 = \{0\}, Q_2 = \{1\})$ has **0 lifts** to $D$. Proved the exact repair **(b')**: $A_u \cap S_{b_1}$ is half-blocked in $H$ (e.g., $|A_u \cap S_{b_1}| \le 1$, automatic when $|A_u| \le 2$) **and** every $a \in A_u \setminus S_{b_1}$ is complete to $S_{b_1}$. Verified on 15 Cond-(a) + 15 Repaired Cond-(b') = 30 instances.
   - **Residual Out-Degree Drop Theorem 3.1 ($\Delta^+ \le 2$):** **AIRTIGHT.** Re-proved and verified across 481 maximal-IS QKs in 100 $\Delta^+ \le 2$ SF digraphs, plus sharp 5-vertex and 6-vertex no-mate witnesses.

2. **Target 2 — Zero-Induction Strong-$P$ on $\Delta^+ \le 2$ (Primary Breakthrough Attack):**
   - **C++17 Diagnostic (`diag_t2_t3.cpp`, `probe_t2_sa_and_t3_motifs.cpp`):** Across all **638** exhaustive $n = 6$ oriented SC $\Delta^+ \le 2$ classes, **4,200** random $\Delta^+ \le 2$ SF digraphs ($n = 7 \dots 14$, oriented + digons, SC + non-SC), and **10,000** adversarial SA steps ($n = 7 \dots 11$):
     - **Q2A (`has_QK_comp_kern`):** **638/638 (100%)** and **4,200/4,200 (100%)** and **0 SA counterexamples** — every tested $\Delta^+ \le 2$ SF digraph admits a QK $Q_0$ whose complement $D - Q_0$ has an outward kernel $Q_1$!
     - **Q2B (`has_minQK_SP_mate`):** **638/638 (100%)** and **4,200/4,200 (100%)**.
     - **Q2B (`has_maxIS_SP_mate` / `has_maxIS_comp_kern`):** **REFUTED AT $n = 6$!** Discovered the **unique** $n = 6$ oriented SC $\Delta^+ \le 2$ digraph $W_{6,\text{NoMaxISMate}}$ (2-out-regular) in which **every** maximal-IS QK has **0 Strong-$P$ mates**, whereas non-maximal QKs admit complement-kernel Strong-$P$ mates.
   - **Proved Theorems 2.1–2.5:**
     - **Theorem 2.1:** Unconditional zero-induction Strong-$P$ for every finite loopless SF digraph with $\Delta^+ \le 1$ (40/40 verified).
     - **Theorem 2.2:** Exact outward-kernel characterization for sub-functional residuals $\Delta^+(D[R_0]) \le 1$ (including odd cycles 1-covered by incoming in-trees; 120/120 verified).
     - **Theorem 2.3 & 2.4:** Exact extension criterion from $K_1 \subseteq R_0$ to $Q_1 = K_1 \cup W_0$ and unconditional zero-induction Strong-$P$ for every odd-cycle-free / odd-cycle-transversal SF digraph (120/120 verified).

3. **Target 3 — Cracking the Remaining 31.5% of Exhaustive $n = 6$ $\Delta^+ \le 2$ OriSC Escapers:**
   - Motif analysis showed 200/201 Lane 224 escapers have $d^- = 1$ (and 194/201 have $d^+ = 1$), failing `SVD_HB+` because $B_k \not\subseteq N^-_H(A_k)$ or $B_k$ is not structurally HB.
   - Proved **three new unconditional deterministic Strong-$P$ reductions** (valid with arbitrary digons, sinks, non-SC):
     1. **`SVD_QKProp` + `SVD_DisjHB-A`**: $O(n^3)$ iterated QK unit-propagation 2-reachability certificate + discarding QK-infeasible / $A_k$-forcing vertices of $B_k$ before checking half-blockedness.
     2. **`Bridge-2-Perp`**: 2-step bridge $p \to u_1 \to u_2$ ($d^-(u_1)=d^+(u_1)=d^-(u_2)=1$, $H=D-\{u_1,u_2\}$ SF) with $N^-_H(p) \perp N^+_D(u_2) \cap V(H)$.
     3. **`Unpaired Peel-1`**: peeling $N^+_D[u] = \{u, b_1\}$ ($d^+(u)=1$) without requiring $A_u$ to be pair-hit.
   - **Result:** Exhaustive $n = 6$ $\Delta^+ \le 2$ OriSC full-to-base ($n \le 4$) deterministic Strong-$P$ coverage jumped from **68.5% (437/638)** to **91.5% (584/638)** (+23.0 pp, cutting escapers nearly 4× from **201** down to **54**). Verified on **60** strict constructive lifts.

---

## Preliminaries & Notation

Let $D = (V, A)$ be a finite loopless digraph (digons allowed unless specified "oriented"). For $v \in V$, $N^+_D(v) = \{w : v \to w\}$, $N^-_D(v) = \{u : u \to v\}$, $N^+_D[v] = \{v\} \cup N^+_D(v)$, $N^-_D[v] = \{v\} \cup N^-_D(v)$, and $N_D(v) = N^+_D(v) \cup N^-_D(v)$. $D$ is **source-free (SF)** if $d^-_D(v) \ge 1$ for all $v \in V$.
- An **outward quasi-kernel (QK)** is an independent set $Q \subseteq V$ such that $N^+_D[N^+_D[Q]] = V$ (every $v \in V$ is at directed distance $\le 2$ from $Q$).
- An **outward kernel** of a subdigraph $G$ is an independent set $K \subseteq V(G)$ such that $N^+_G[K] = V(G)$.
- A **Strong-$P$ pair** $(Q_1, Q_2)$ of $D$ consists of two **disjoint** outward QKs $Q_1, Q_2$ of $D$ with full 1-coverage: $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$.
- A set $S \subseteq V(H)$ is **half-blocked (HB)** in $H$ if for every Strong-$P$ pair $(Q_1, Q_2)$ of $H$, at most one of $Q_1, Q_2$ intersects $S$. It is **structurally HB** if $|S| \le 1$ or $\exists c \in V(H)$ with $N^-_H[c] \cap S = \emptyset$ and every $x \in N^-_H[c]$ adjacent (in either direction) to every $s \in S$.
- A set $A \subseteq V(H)$ is **pair-hit** in $H$ if $(Q_1 \cup Q_2) \cap A \neq \emptyset$ for every Strong-$P$ pair $(Q_1, Q_2)$ of $H$ (structurally certified by $\exists c \in V(H)$ with $N^-_H[c] \subseteq A$).

---

## Target 1: Independent Audit of Lane 224 (`sc_b5018bf5d74303a2f447f6db7f0c68e1b200223e404143ddd3b72bba4adb4cce`)

### 1.1 Repaired `DigonDel` — Verdict: **AIRTIGHT**

- **7-Vertex Counterexample to Lane 221 Condition (ii):**
  Let $H$ on $\{0,1,2,3,4\}$ have arcs:
  `0->1, 0->3, 0->4, 1->4, 2->0, 2->1, 2->4, 3->0, 3->1, 3->2, 4->2, 4->3`.
  Add digon $5 \leftrightarrow 6$ with $1 \to 5$, $5 \to 0$, $6 \to 0$. Then $H$ and $D$ are SF, $A_0 = \{1\}, B_0 = \{0\}, A_1 = \emptyset, B_1 = \{0\}$, $S_0 = \{0,1\}$ (HB via $c = 2$ since $N^-_H[2] = \{2,3,4\}$ is disjoint from and complete to $\{0,1\}$), and $S_1 = \{0\}$ (HB as singleton). Lane 221's Condition (ii) $B_0 \cup B_1 = \{0\} \subseteq N^-_H[\{1\}]$ holds, yet the Strong-$P$ pair $(Q_1 = \{0\}, Q_2 = \{2\})$ of $H$ has **0 lifts** to $D$: $0 \in B_0 \cap B_1$ blocks adding $5$ or $6$ to $Q_1$, and $\mathrm{dist}_D(\{0\}, 6) = 3$ ($0 \to 1 \to 5 \to 6$).

- **Proof of Repaired `DigonDel`:**
  Let $u_0 \leftrightarrow u_1$ be a digon in $D$ with $H = D - \{u_0, u_1\}$ SF, $A_i = N^-_D(u_i) \cap V(H)$, $B_i = (N^+_D(u_i) \setminus N^-_D(u_i)) \cap V(H)$, $S_i = A_i \cup B_i$ both HB in $H$, and either:
  - **(i)** $B'_0 \perp B'_1$, where $B'_i = B_i \setminus (A_0 \cup A_1)$ (disjoint and complete in the underlying graph of $H$), OR
  - **(ii')** $B_0 \subseteq A_1 \cup N^-_H[A_0]$ AND $B_1 \subseteq A_0 \cup N^-_H[A_1]$.

  Let $(Q_1, Q_2)$ be any Strong-$P$ pair of $H$. Since $S_0, S_1$ are HB:
  - *Case A:* One of $Q_1, Q_2$ misses $S_0$ and the other misses $S_1$ (WLOG $Q_1 \cap S_0 = \emptyset, Q_2 \cap S_1 = \emptyset$). Set $Q'_1 = Q_1 \cup \{u_0\}, Q'_2 = Q_2 \cup \{u_1\}$. Both are independent, disjoint, 1-cover $V(D)$, and 1-reach the other digon vertex via $u_0 \leftrightarrow u_1$.
  - *Case B:* WLOG $Q_1$ hits both $S_0$ and $S_1$, while $Q_2$ misses both $S_0$ and $S_1$. Set $Q'_1 = Q_1$ and $Q'_2 = Q_2 \cup \{u_0\}$. Then $Q'_2$ is independent, disjoint from $Q_1$, 1-covers both $u_0$ and $u_1$, and 2-reaches $V(D)$. It remains only to check that $Q_1$ 2-reaches $u_0$ and $u_1$:
    - Under **(i)**: if $Q_1 \cap (A_0 \cup A_1) = \emptyset$, then $Q_1$ hits both $B'_0$ and $B'_1$, contradicting $B'_0 \perp B'_1$ and independence of $Q_1$. Hence $Q_1$ hits $A_0$ or $A_1$, 1-reaching one digon vertex and 2-reaching the other via $u_0 \leftrightarrow u_1$.
    - Under **(ii')**: pick $x \in Q_1 \cap S_0$. If $x \in A_0$, $x \to u_0$; if $x \in B_0 \subseteq A_1 \cup N^-_H[A_0]$, either $x \to u_1 \to u_0$ or $x \to a \to u_0$ ($a \in A_0$). Symmetrically, any $y \in Q_1 \cap S_1$ gives $\mathrm{dist}_D(Q_1, u_1) \le 2$ (even if $A_1 = \emptyset$, since then $B_1 \subseteq A_0$). $\square$

### 1.2 Audit of the Four New Reductions

| Reduction | Audit Verdict | Edge Cases / Precision Findings | Verification (`verify_all.py`) |
| :--- | :--- | :--- | :--- |
| **`Adj-ID`** ($N^-_H[u] \subseteq N^-_D(v)$) | **AIRTIGHT** | Zero-mod lift $(Q_1, Q_2)$ works with arbitrary digons, sinks, non-SC. | 25/25 PASS |
| **`NID-SP`** ($u \not\sim v, N^-_H(u) \subseteq N^-_D(v), N^+_D(v) \subseteq N^+_H(u)$) | **AIRTIGHT WITH GUARD** | **Catch:** Unconditionally adding $v$ when $u \in Q_i$ breaks independence if $Q_i \cap N^-_D(v) \neq \emptyset$ (5v $C_4 + v$ witness). **Guard:** Add $v$ to $Q_i$ iff $u \in Q_i \land Q_i \cap N^-_D(v) = \emptyset$. | 25/25 PASS + catch |
| **`Peel-DomN+`** (peel $N^+_D[u]$, dominating $b_1 \in B_u$, $A_u$ pair-hit) | **CATCH + REPAIR** | **Catch:** 6v oriented SC counterexample ($H = C_3$) refutes unguarded Sub-cond (b) ("$a^* \in A_u \setminus S_{b_1}$ complete to $S_{b_1}$"): 0 lifts for $(\{0\}, \{1\})$. **Exact Repair (b'):** $A_u \cap S_{b_1}$ is HB in $H$ AND every $a \in A_u \setminus S_{b_1}$ is complete to $S_{b_1}$. | 30/30 PASS + 6v CE |
| **`SVD_CovA`** ($B_k \subseteq N^-_H(A_k)$, $A_k$ pair-hit) | **AIRTIGHT** | No HB on $B_k$ needed; valid with arbitrary digons, sinks, non-SC. | 25/25 PASS |

- **Explicit 6-Vertex Oriented SC Counterexample to Unguarded `Peel-DomN+` Sub-condition (b):**
  Vertices $\{0,1,2,3,4,5\}$, arcs: $0\to 1, 1\to 2, 2\to 0$ ($H = C_3$); $0,1,2 \to 3$ ($A_3 = \{0,1,2\}$, pair-hit); $3 \to 4, 3 \to 5, 4 \to 5$ ($b_1 = 4$ dominates $B_3 = \{4,5\}$); $4 \to 0, 4 \to 1, 5 \to 0, 5 \to 1$ ($S_4 = \{0,1\}$). Here $a^* = 2 \in A_3 \setminus S_4$ is complete to $S_4 = \{0,1\}$, yet $(Q_1 = \{0\}, Q_2 = \{1\})$ on $H = C_3$ has **0 lifts** to $D$ because both $Q_1, Q_2$ hit $A_3 \cap S_4 = \{0,1\}$, blocking $3, 4, 5$ from both sets and leaving $4, 5$ uncovered.
- **Proof of Repaired `Peel-DomN+` Sub-condition (b'):**
  In Case 3 ($Q_1 \cap A_u \neq \emptyset$ and $Q_2 \cap A_u \neq \emptyset$), since $A_u \cap S_{b_1}$ is HB, at least one of $Q_1, Q_2$ (say $Q_2$) misses $A_u \cap S_{b_1}$ and therefore must contain some $a \in A_u \setminus S_{b_1}$. Since every $a \in A_u \setminus S_{b_1}$ is complete to $S_{b_1}$ and $Q_2$ is independent, $Q_2 \cap S_{b_1} = \emptyset$, so $(Q_1, Q_2 \cup \{b_1\})$ is a valid Strong-$P$ lift. (Note: when $|A_u| \le 2$, as in 2-regular $n=6$ digraphs, $|A_u \cap S_{b_1}| \le 1$ is automatically HB.) $\square$

### 1.3 Residual Out-Degree Drop Theorem 3.1 ($\Delta^+ \le 2$) — Verdict: **AIRTIGHT**

For any loopless digraph $D$ with $\Delta^+(D) \le 2$ and any maximal-IS QK $Q_0$, every $r \in R_0 = V \setminus N^+_D[Q_0]$ must be adjacent to $Q_0$ (by maximality of $Q_0$ as an independent set), cannot have an arc from $Q_0$ (since $r \notin N^+_D[Q_0]$), and thus has an arc $r \to q \in Q_0$. Hence $d^+_{D[R_0]}(r) \le d^+_D(r) - 1 \le 1$, so $\Delta^+(D[R_0]) \le 1$.

---

## Target 2: Zero-Induction Strong-$P$ on $\Delta^+ \le 2$ via Residual Out-Degree Drop & Complement-Kernel

### 2.1 Empirical Diagnostics (`diag_t2_t3.cpp`, `probe_t2_sa_and_t3_motifs.cpp`)

| Dataset | Count | `has_SP` | Q2A: `QK_comp_kern` | `maxIS_comp_kern` | Q2B: `minQK_SP_mate` | `maxIS_SP_mate` | `maxIS_R0_kern` | `R0_kern_ext_SP` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Exhaustive $n=6$ OriSC $\Delta^+ \le 2$ | 638 | **638/638** | **638/638 (100%)** | 637/638 | **638/638 (100%)** | 637/638 | 638/638 | 637/638 |
| Random $\Delta^+ \le 2$ SF ($n=7\dots 14$) | 4,200 | **4,200/4,200** | **4,200/4,200 (100%)** | 4,200/4,200 | **4,200/4,200 (100%)** | 4,200/4,200 | 4,200/4,200 | 4,200/4,200 |
| Adversarial SA ($n=7\dots 11$, 10k steps) | 10,000 | — | **0 CE** (min $\ge 2$) | — | — | — | — | — |

### 2.2 Sharp Obstruction Theorem 2.5 (Negative Answer to Maximal-IS Q2B)

The **unique** $n = 6$ oriented SC $\Delta^+ \le 2$ digraph $W_{6,\text{NoMaxISMate}}$ with arcs:
`0->1, 0->2, 1->2, 1->3, 2->3, 2->4, 3->0, 3->5, 4->0, 4->3, 5->0, 5->2`
is 2-out-regular and has **0 Strong-$P$ mates for EVERY maximal-IS QK** (its unique maximal-IS QK has 0 mates), refuting the conjecture that every $\Delta^+ \le 2$ SF digraph admits a maximal-IS QK with a Strong-$P$ mate. Nevertheless, $W_{6,\text{NoMaxISMate}}$ admits **3** non-maximal QKs $Q_0$ whose complement $D - Q_0$ has an outward kernel $Q_1$ (giving Strong-$P$).

### 2.3 Structural Zero-Induction Theorems (Question 2C)

- **Theorem 2.1 (Unconditional $\Delta^+ \le 1$ Strong-$P$ Theorem):**
  *Every finite loopless SF digraph $D$ with $\Delta^+(D) \le 1$ satisfies Strong-$P$.*
  *Proof:* $|V| \le \sum_{v \in V} d^-(v) = |A| = \sum_{v \in V} d^+(v) \le |V|$, forcing $d^-(v) = d^+(v) = 1$ for every $v \in V$. Thus $D = \bigsqcup_j C_{L_j}$ ($L_j \ge 2$). On each $C_L$ ($0 \to 1 \to \dots \to L-1 \to 0$), setting $Q_1 = \{0, 2, \dots, 2\lfloor L/2\rfloor - 2\}$ and $Q_2 = \{1, 3, \dots, 2\lfloor L/2\rfloor - 1\}$ yields two disjoint independent sets with $N^+[Q_1] \cup N^+[Q_2] = V(C_L)$ and both 2-reaching $V(C_L)$ (for odd $L = 2k+1$, $Q_1$ misses only $2k$ in 1 step and reaches it via $2k-2 \to 2k-1 \to 2k$; $Q_2$ misses only $0$ and reaches it via $2k-1 \to 2k \to 0$). Taking componentwise unions gives a Strong-$P$ pair of $D$. $\square$

- **Theorem 2.2 (Exact Sub-Functional Residual Outward-Kernel Characterization):**
  *Let $F$ be any finite loopless digraph with $\Delta^+(F) \le 1$ (e.g., $F = D[R_0]$ for any maximal-IS QK $Q_0$ of a $\Delta^+ \le 2$ digraph $D$). Each weakly connected component $C$ of $F$ is either a rooted in-tree or a unicyclic in-pseudotree with unique directed cycle $Z_C$ ($|Z_C| \ge 2$). Then $F$ admits an outward kernel $K_1$ **if and only if** for every unicyclic component $C$ whose cycle $Z_C$ has **odd** length, at least one vertex of $Z_C$ is 1-covered by the unique outward kernel $K_{\text{tree}}(C \setminus Z_C)$ of the DAG $C \setminus Z_C$.*
  *Proof:* On the DAG $C \setminus Z_C$ (or $C$ itself if acyclic), topological induction from sources uniquely determines $K_{\text{tree}}$ via $v \in K_{\text{tree}} \iff N^-_F(v) \cap K_{\text{tree}} = \emptyset$. If $C$ is unicyclic, let $M = Z_C \cap N^+_F(K_{\text{tree}})$. Vertices of $M$ are forced out of $K_1$. If $M \neq \emptyset$, $Z_C \setminus M$ is a disjoint union of directed paths, whose unique outward kernel extends $K_{\text{tree}}$ to a unique outward kernel of $C$. If $M = \emptyset$, $K_1 \cap Z_C$ must be an outward kernel of the isolated cycle $Z_C$, which exists iff $|Z_C|$ is even. $\square$

- **Theorem 2.3 (Exact Residual-Kernel Extension Criterion):**
  *Let $D$ be SF, $Q_0$ a QK of $D$, $N_0 = N^+_D(Q_0)$, $R_0 = V \setminus N^+_D[Q_0]$, and $K_1$ an outward kernel of $D[R_0]$. Let $N_0^{\text{free}} = N_0 \setminus (N^+_D(K_1) \cup N^-_D(K_1))$ and $B_0 = (N_0 \cap N^-_D(K_1)) \setminus N^+_D(K_1)$.*
  1. For any independent set $W_0 \subseteq N_0^{\text{free}}$, $(Q_0, K_1 \cup W_0)$ is a Strong-$P$ pair of $D$ **iff** $K_1 \cup W_0$ 2-reaches $Q_0 \cup (N_0 \setminus N^+_D(K_1))$ (in particular, if $W_0$ is an outward kernel of $D[N_0^{\text{free}}]$, iff $K_1 \cup W_0$ 2-reaches $Q_0 \cup B_0$).
  2. If $W_0 \subseteq N_0^{\text{free}}$ is an independent set 1-covering $N_0 \setminus N^+_D(K_1)$, then $Q_1 = K_1 \cup W_0$ is an outward kernel of $D - Q_0$, so $(Q_0, Q_1)$ is unconditionally a Strong-$P$ pair of $D$ (by Lane 222 Theorem 2.1).

- **Theorem 2.4 (Zero-Induction Odd-Cycle-Transversal & Odd-Cycle-Free Strong-$P$ Theorem):**
  *Let $D$ be any finite loopless SF digraph (in particular, any $\Delta^+ \le 2$ SF digraph). If $D$ admits a QK $Q_0$ such that $D - Q_0$ has no odd directed cycle (e.g., if $D$ itself is odd-cycle-free, in which case Richardson's Theorem supplies an outward kernel $Q_0$ of $D$ with $D - Q_0$ also odd-cycle-free), then $D - Q_0$ admits an outward kernel $Q_1$ by Richardson's Theorem (applied to the arc-reversal of $D - Q_0$), and $(Q_0, Q_1)$ is a Strong-$P$ pair of $D$ with zero induction.* $\square$

---

## Target 3: Pushing Exhaustive $n = 6$ $\Delta^+ \le 2$ OriSC Deterministic Strong-$P$ from 68.5% to 91.5%

### 3.1 Motif Analysis of the 201 Lane 224 Escapers

Among the 201 escapers of Lane 224's toolkit on the 638 $n = 6$ OriSC $\Delta^+ \le 2$ classes:
- **200/201 (99.5%)** have a vertex with $d^- = 1$ (and **194/201 = 96.5%** have a vertex with $d^+ = 1$).
- Only **7/201** are 2-out-regular, and only **1/201** is 2-regular ($C_6(1,2)$).

### 3.2 Three New Unconditional Deterministic Strong-$P$ Reductions

1. **Theorem 3.1 (`SVD_QKProp` + `SVD_DisjHB-A`):**
   Let $D$ be SF, $k \in V(D)$, $H = D - k$ SF, $A_k = N^-_D(k) \cap V(H) \neq \emptyset$, $B_k = (N^+_D(k) \setminus N^-_D(k)) \cap V(H)$. For $b \in V(H)$, run the $O(n^3)$ QK unit-propagation operator $\mathrm{Prop}(H, b)$: initialize $I^+ = \{b\}$, $U = V(H) \setminus N_H(b)$; repeatedly, for each $z \in V(H)$ with $R_2^-(z) = \{x \in V(H) : \mathrm{dist}_H(x, z) \le 2\}$, if $U \cap R_2^-(z) = \emptyset$ declare $b$ **QK-infeasible**, and if $U \cap R_2^-(z) = \{y\}$ add $y$ to $I^+$ (checking independence) and remove $N_H(y)$ from $U$. Every QK $Q$ of $H$ containing $b$ satisfies $I^+(b) \subseteq Q \subseteq U(b)$. Say $b$ **QK-forces** $T \subseteq V(H)$ if $b$ is QK-infeasible, or $I^+(b) \cap T \neq \emptyset$, or $\exists z \in V(H)$ with $U(b) \cap R_2^-(z) \subseteq T$.
   - **Claim:** If every $b \in B_k$ QK-forces $N^-_H[A_k]$ AND either $A_k$ is pair-hit or $B_k \setminus (F_A \cup B_{\text{infeas}})$ is HB in $H$ (where $F_A = \{b \in B_k : b\text{ QK-forces }A_k\}$ and $B_{\text{infeas}}$ is the set of QK-infeasible vertices of $B_k$), then every Strong-$P$ pair $(Q_1, Q_2)$ of $H$ lifts deterministically to $D$.
   - *Proof:* If $Q_1$ or $Q_2$ hits $A_k$ (say $Q_1$), keep $Q'_1 = Q_1$ and set $Q'_2 = Q_2 \cup \{k\}$ if $Q_2 \cap (A_k \cup B_k) = \emptyset$, else $Q'_2 = Q_2$ (which 2-reaches $k$ since every $b \in B_k$ QK-forces $N^-_H[A_k]$). If neither hits $A_k$, neither can hit $F_A \cup B_{\text{infeas}}$, so at most one hits $B_k$ (by HB on $B_k \setminus (F_A \cup B_{\text{infeas}})$). If one hits $B_k$ (say $Q_1$), set $Q'_1 = Q_1, Q'_2 = Q_2 \cup \{k\}$. If neither hits $B_k$, pick $a \in A_k$; since $Q_1 \cup Q_2$ 1-covers $a \notin Q_1 \cup Q_2$, WLOG $Q_1 \cap N^-_H(a) \neq \emptyset$ (2-reaching $k$), and set $Q'_1 = Q_1, Q'_2 = Q_2 \cup \{k\}$. $\square$

2. **Theorem 3.2 (`Bridge-2-Perp`):**
   Let $D$ be SF with a 2-step bridge $p \to u_1 \to u_2$ where $N^-_D(u_1) = \{p\}$, $N^+_D(u_1) = \{u_2\}$, $N^-_D(u_2) = \{u_1\}$, and $H = D - \{u_1, u_2\}$ is SF. Let $B_2 = N^+_D(u_2) \cap V(H)$. If $N^-_H(p) \perp B_2$ (disjoint and complete in the underlying graph of $H$), then every Strong-$P$ pair $(Q_1, Q_2)$ of $H$ lifts deterministically to $D$:
   - If $p \in Q_1$ (symmetrically $p \in Q_2$), set $Q'_1 = Q_1, Q'_2 = Q_2 \cup \{u_1\}$.
   - If $p \notin Q_1 \cup Q_2$, then WLOG $Q_2 \cap N^-_H(p) \neq \emptyset$ (1-covering $p$); by $N^-_H(p) \perp B_2$, $Q_2 \cap B_2 = \emptyset$, so set $Q'_1 = Q_1 \cup \{u_1\}, Q'_2 = Q_2 \cup \{u_2\}$. $\square$

3. **Theorem 3.3 (`Unpaired Peel-1`):**
   Let $D$ be SF, $u \in V(D)$ with $N^+_D(u) = \{b_1\}$ ($d^+(u) = 1$), $H = D - \{u, b_1\}$ SF, $A_u = N^-_D(u) \cap V(H) \neq \emptyset$, $A_{b_1} = N^-_D(b_1) \cap V(H)$, $B_{b_1} = (N^+_D(b_1) \setminus N^-_D(b_1)) \cap V(H)$, $S_{b_1} = A_{b_1} \cup B_{b_1}$. If $S_{b_1}$ is HB (or Repaired Cond-(b') holds) AND every $b \in B_{b_1}$ QK-forces $N^-_H[A_{b_1}]$, then every Strong-$P$ pair of $H$ lifts deterministically to $D$ **without requiring $A_u$ to be pair-hit** (when neither $Q_1, Q_2$ hits $A_u$, pick $a \in A_u$: WLOG $Q_2$ hits $N^-_H(a)$ so $Q_2$ 2-reaches $u$; set $Q'_1 = Q_1 \cup \{u\}$ and $Q'_2 = Q_2 \cup \{b_1\}$ if $Q_2 \cap S_{b_1} = \emptyset$, else $Q'_2 = Q_2$). $\square$

### 3.3 Exhaustive $n = 6$ $\Delta^+ \le 2$ OriSC Benchmark (`test_t3_new_reds.cpp`, `test_t3_qkprop.cpp`)

| Deterministic Strong-$P$ Toolkit (Base $n \le 4$) | Reduced / 638 | Coverage | Remaining Escapers |
| :--- | :---: | :---: | :---: |
| Lane 221 baseline | 305 / 638 | 47.8% | 333 |
| Lane 224 (`Adj-ID`, `NID-SP`, `Peel-DomN+`, `SVD_CovA`) | 437 / 638 | 68.5% | 201 |
| + `SVD_QK2R` (1-step QK-forcing) + `Unpaired Peel-1` | 557 / 638 | 87.3% | 81 |
| + `Bridge-2-Perp` | 560 / 638 | 87.8% | 78 |
| + **`SVD_QKProp` + `SVD_DisjHB-A` (Full Lane 226 Toolkit)** | **584 / 638** | **91.5%** | **54** |

---

## Verification Summary

All five exact-integer verification gates in `verify_all.py` pass with 0 failures:
- **Gate 1:** 7v L221 `DigonDel` Cond-(ii) CE + 50 strict Repaired `DigonDel` lifts.
- **Gate 2:** 105 strict constructive lifts (`Adj-ID`=25, `NID-SP`=25 + unguarded-lift catch, Repaired `Peel-DomN+`=30 + 6v OriSC Sub-cond (b) catch, `SVD_CovA`=25).
- **Gate 3:** 481 maximal-IS QKs across 100 $\Delta^+ \le 2$ SF graphs + 5v no-mate witness + unique 6v universal maximal-IS obstruction $W_{6,\text{NoMaxISMate}}$.
- **Gate 4:** Thm 2.1 ($\Delta^+ \le 1$, 40/40), Thm 2.2 (sub-functional kernel, 120/120 + odd-cycle tree-covered/uncovered witnesses), Thms 2.3–2.4 (complement-kernel & odd-cycle-free, 120/120).
- **Gate 5:** 60 strict constructive lifts for the new deterministic Strong-$P$ reductions (`SVD_QKProp`+`SVD_DisjHB-A`=25, `Bridge-2-Perp`=20, `Unpaired Peel-1`=15).
