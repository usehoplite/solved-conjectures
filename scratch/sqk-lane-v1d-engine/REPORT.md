# SQK Lane 61: Sharp Refutation of V1D-SQK (General, SC Oriented, Unblocked, & 2-KP) + Essential-$N^+(t)$ Pair-Deletion & Positive Theorems

## Executive Summary

We **sharply refuted** the universal **Vertex 1-Domination SQK (V1D-SQK)** conjecture ($\forall v \in V,\, \exists Q \in \mathcal{Q}(D)$ with $|Q| \le \lfloor n/2 \rfloor$ and $v \in N^+_D[Q]$) — which had survived exhaustive verification through $n \le 5$ (all digraphs), $n = 6$ (oriented), and SA through $n \le 16$ in Lanes 57 & 59 — across **general oriented**, **strongly connected oriented**, **unblocked**, and **2-kernel-perfect (dichromatic number 2)** source-free digraphs, while also proving the exact structural exclusions on minimum counterexamples and three clean unconditional positive theorems (Universal Pair 1-Domination, Universal $V_2$-Dominator Join, and unconditional V1D-SQK for all 1-KP / out-kernel-perfect digraphs).

### Headline Results Table

| Property / Class | Status | Witness / Proof | Exact Value / Ratio |
| :--- | :--- | :--- | :--- |
| **Integral V1D-SQK (oriented, sf, 2-acyclic / 2-KP)** | **REFUTED** | $D_{\mathrm{sink}}(8, 4)$ ($n = 25$, 0 digons) | $\min \lvert Q \rvert = 13 > 12 = \lfloor 25/2 \rfloor$ |
| **Integral V1D-SQK (SC oriented, 0 sinks, 2-KP)** | **REFUTED** | $D_{\mathrm{sc}}(10, 5)$ ($n = 31$, 0 digons, 0 sinks) | $\min \lvert Q \rvert = 16 > 15 = \lfloor 31/2 \rfloor$ |
| **Integral V1D-SQK (SC, 100% unblocked)** | **REFUTED** | $D_{\mathrm{unb1}}(10, 5)$ ($n = 31$, 100% unblocked) | $\min \lvert Q \rvert = 16 > 15 = \lfloor 31/2 \rfloor$ |
| **Fractional V1D-FSQK $\le 1/2$ (SC, 100% unblocked)** | **REFUTED** | $D_9$ ($n = 9$, 100% unblocked, SC) | Exact $\mathrm{val}_{\mathrm{V1D\text{-}FSQK}}(D_9, 0) = 3/5 > 1/2$ |
| **Asymptotic V1D-SQK Ratio (oriented / SC / unblocked)** | **$\ge 2/3$** | $T_{2m+1}$-core families ($T_5$: $n=31$; $T_7$: $n=42$) | $\frac{2m+1}{3m+2} n - O(1) \to \frac{2}{3} n$ |
| **1-KP (Out-Kernel-Perfect) Integral V1D-SQK** | **PROVED** | Theorem 2.3 (8-line unconditional, incl. digons) | $\le \lfloor n/2 \rfloor$ |
| **Universal Pair 1-Domination (2-Target CL)** | **PROVED** | Theorem 2.1 (6-line unconditional, incl. digons) | $\forall u, v,\, \exists Q \in \mathcal{Q}(D),\, \{u,v\} \subseteq N^+[Q]$ |
| **Complete Join $D_1 \vee D_2$ with $D_{\mathrm{dom}} \neq \emptyset$** | **PROVED** | Theorem 2.2 (6-line unconditional, incl. digons) | $\le \lfloor n/2 \rfloor$ for all $t \in V(D)$ |
| **Source-Free Cographs & 4-Colorable ($\chi \le 4$)** | **0 CEs** | 12,668 cograph joins ($n \le 16$); 779 exact 4-col LPs ($\ge 1/2$) & SA ($n \le 19$) | Open (no CE found; $D_{\mathrm{sink}}$ has $\chi = 5$ and induced $P_4$) |

**Consequence for Full SQK & Strict Even-Order SQK:** Refuting V1D-SQK kills the induction step `V1D-SQK(n-1) => Full SQK(n)`, **not** Full SQK or Strict Even-Order SQK itself: indeed, $\gamma_{QK}(D_{\mathrm{sink}}(8, 4)) = 1$ via $Q = \{1\}$ (which 2-dominates $t = 0$ via $1 \to 2 \to 0$ without 1-dominating $t = 0$).

---

## 1. Target 1 — Essential-$N^+(t)$ Pair-Deletion & Exact V1D-SQK Refutations

### 1.1 Structural Exclusions on a Minimum V1D-SQK Counterexample $(D, t)$

Let $(D, t)$ be a minimum counterexample to V1D-SQK (minimum $n \ge 6$, then minimum arcs). From Lanes 57 & 59, $d^+(t) \ge 1$ and every $x \in N^+(t)$ is essential, i.e., its private out-neighborhood $P(x) := \{y \in N^+(x) : N^-_D(y) = \{x\}\}$ is nonempty (and always an independent set since no vertex outside $\{x\}$ has an arc into $P(x)$).

**Theorem 1.1 (Essential-$N^+(t)$ Pair-Deletion & 2-Step Private-Chain Exclusion).**
*In any minimum V1D-SQK counterexample $(D, t)$, let $x \in N^+(t)$ have $|P(x)| = 1$ with $P(x) = \{y\}$ and $y \neq t$. Define:*
- $A_0 := \{x, y\}$,
- $A_1 := \{z \in V \setminus A_0 : N^-_D(z) \subseteq A_0\}$ (every $z \in A_1$ satisfies $y \to z$ since $P(x) = \{y\}$),
- $A_2 := \{w \in V \setminus (A_0 \cup A_1) : N^-_D(w) \subseteq A_0 \cup A_1\}$ (every $w \in A_2$ has an in-neighbor $z \in A_1$, hence $y \to z \to w$).

*If $t \notin A_1 \cup A_2$ and $D' := D - (A_0 \cup A_1 \cup A_2)$ is source-free, then for **every** $Q' \in \mathcal{Q}(D')$ with $|Q'| \le \lfloor |V(D')|/2 \rfloor$ and $t \in N^+_{D'}[Q']$:*
1. $N^+_D(y) \cap Q' \neq \emptyset$, and
2. if $A_1 = \emptyset$, also $t \notin Q'$ and $N^-_D(x) \cap Q' = \emptyset$.

*Proof.* Since $|V(D')| \le n - 2$, we have $|Q'| \le \lfloor (n-2)/2 \rfloor = \lfloor n/2 \rfloor - 1$. In $D$, $Q'$ already 2-dominates $V(D')$ and $x$ (via $t \in N^+_{D'}[Q']$ and $t \to x$). Consider $Q := Q' \cup \{y\}$. Notice $y$ 1-dominates $A_1$ and 2-dominates $A_2$, so $Q$ 2-dominates all of $V(D)$, 1-dominates $t$, and satisfies $|Q| = |Q'| + 1 \le \lfloor n/2 \rfloor$. By minimality of $(D, t)$, $Q$ must fail to be independent. Since $N^-_D(y) = \{x\}$ and $x \notin Q'$, there is no arc from $Q'$ to $y$; hence $N^+_D(y) \cap Q' \neq \emptyset$. Moreover, if $A_1 = \emptyset$ and either $t \in Q'$ or $N^-_D(x) \cap Q' \neq \emptyset$, then $x \in N^+_D(Q')$, so $y \in N^{++}_D(Q')$ and $Q' \in \mathcal{Q}(D)$ already contradicts minimality. $\square$

**Corollary 1.2 (No Single-Private-Sink Out-Neighbor of $t$, Even for Odd $n$).**
*In a minimum V1D-SQK counterexample $(D, t)$, no $x \in N^+(t)$ with $|P(x)| = 1$ ($P(x) = \{y\}, y \neq t$) can have $y$ a sink, nor $N^+_D(y) \subseteq \{x\} \cup A_1$ when $D - (A_0 \cup A_1 \cup A_2)$ is source-free and $t \notin A_1 \cup A_2$.*

**Sharpness:** Our counterexample $D_{\mathrm{sink}}(8, 4)$ ($n = 25$) evades Corollary 1.2 precisely by having $|P(1)| = 8 \ge 2$!

### 1.2 Explicit Infinite Families Refuting Integral V1D-SQK

**Construction 1 ($D_{\mathrm{sink}}(r, s)$ — Oriented, Source-Free, 2-Acyclic / 2-KP, min $n = 25$):**
- Core vertices $\{0, 1, 2, 3, 4\}$ with target $t = 0$: arcs $0 \to 1$, $1 \to \{2, 3, 4\}$, $\{2, 3, 4\} \to 0$, and the 3-cycle $2 \to 3 \to 4 \to 2$.
- Sink leaves: $r$ leaves $A_1, \dots, A_r$ with unique in-arc $1 \to A_j$, and $s$ leaves $B_{i,1}, \dots, B_{i,s}$ per $b_i \in \{2, 3, 4\}$ with unique in-arc $b_i \to B_{i,j}$. Total order $n = 5 + r + 3s$.
- **Exact V1D-QKs at $t = 0$:** Since $N^-[0] = \{0, 2, 3, 4\}$ and leaves have out-degree 0:
  - $0 \in Q \implies Q = \{0\} \cup B$, size $1 + 3s$.
  - $b_i \in Q \implies Q = \{b_i\} \cup A \cup B_{i-1}$, size $1 + r + s$.
- Setting $r = 2s$: $n = 5 + 5s$ and $\min_{Q \in \mathrm{V1D}(D, 0)} |Q| = 1 + 3s = \frac{3}{5} n - 2$.
  - For $s = 4, r = 8$: **$n = 25$, $\lfloor 25/2 \rfloor = 12$, $\min |Q| = 13 > 12$!**
  - **2-Acyclic (hence 2-KP):** $V_2 = \{1, 3, 4\}$ induces the transitive tournament $1 \to 3 \to 4$ (acyclic $\implies$ 1-KP), and $V_1 = V \setminus V_2$ has only arcs $2 \to 0$ and $2 \to B_1$ (acyclic $\implies$ 1-KP).

**Construction 2 ($D_{\mathrm{sc}}(r, s)$ — Strongly Connected, Oriented, 0 Sinks, 0 Digons, 2-Acyclic / 2-KP, min $n = 31$):**
- Add one vertex $z = 5$ to $D_{\mathrm{sink}}(r, s)$ with arcs $0 \to z$, $z \to 1$, and $v \to z$ for every leaf $v \in A \cup B$.
- Total order $n = 6 + r + 3s$. Every leaf only reaches $\{z, 1\}$ within distance 2 (never another leaf), and $z$ cannot enter any V1D-QK (blocked by $0 \to z$ and by leaf $\to z$).
- Setting $r = 2s$: for $s = 5, r = 10$, **$n = 31$, $\lfloor 31/2 \rfloor = 15$, $\min |Q| = 16 > 15$!**
- **2-Acyclic (hence 2-KP):** $V_2 = \{5, 1, 3, 4\}$ is acyclic ($5 \to 1 \to 3 \to 4$) and $V_1 = V \setminus V_2$ is acyclic.

**Construction 3 (Regular Tournament Core $T_{2m+1}$ — Asymptotic Ratio $\to 2/3$):**
- Replace $C_3 = \{2, 3, 4\}$ by the regular tournament $T_{2m+1}$ ($k = 2m+1$, each vertex covers $m+1$ and misses $m$ leaf-groups). Setting $r = (m+1)s$ gives $n = 2m + 3 + (3m+2)s$ and $\min |Q| = 1 + (2m+1)s = \frac{2m+1}{3m+2} n - O(1) \to \frac{2}{3} n$.
- Verified in `verify_all.py`: $T_5$ ($s=3$, $n=31$, $\min = 16 > 15$) and $T_7$ ($s=3$, $n=42$, $\min = 22 > 21$).

---

## 2. Target 2 — Unblocked, Cographs, and 1-KP / 2-KP / 4-Colorable Digraphs

### 2.1 Unblocked Digraphs: Sharp Refutation of BOTH V1D-FSQK $\le 1/2$ and Integral V1D-SQK

1. **Fractional V1D-FSQK $\le 1/2$ Refuted ($D_9$, $n = 9$, SC, 100% Unblocked):**
   - Core $\{0, 1, 2, 3, 4\}$ as in $D_{\mathrm{sink}}$, plus 4 digon-leaves $5, 6, 7, 8$ with $u \leftrightarrow u+4$ for $u \in \{1, 2, 3, 4\}$.
   - Every vertex is a local-in-king ($N^-(u) \subseteq N^{++}[u]$), so $D_9$ is 100% unblocked and strongly connected.
   - At $t = 0$, the dual weight $w(5) = 2/5,\, w(6) = w(7) = w(8) = 1/5$ satisfies $w(Q) \ge 3/5$ for all 8 V1D-QKs, matched by the primal distribution $\frac{2}{5}\{0,6,7,8\} + \frac{1}{5}\{2,5,8\} + \frac{1}{5}\{3,5,6\} + \frac{1}{5}\{4,5,7\}$ with max vertex load $3/5$.
   - Hence **exact $\mathrm{val}_{\mathrm{V1D\text{-}FSQK}}(D_9, 0) = 3/5 > 1/2$**, resolving Lane 59's open balanced $U^+/U^-$ overlap case negatively.

2. **Integral V1D-SQK Refuted ($D_{\mathrm{unb1}}(10, 5)$, $n = 31$, SC, 100% Unblocked):**
   - Take $D_{\mathrm{sc}}(r, s)$ and add digons $z \leftrightarrow b_i$ for $b_i \in \{2, 3, 4\}$.
   - Then $A_j \to z \to 1$ and $B_{i,j} \to z \to b_i$ make every leaf a local-in-king without any leaf 2-dominating another leaf (leaf-to-leaf distance $\ge 3$), while $z \to \{1, 2, 3, 4\} \to \{0\} \cup A \cup B$ makes $z$ a local-in-king and $\{0, 2, 3, 4\} \to z$ prevents $z$ from entering any V1D-QK at $t = 0$.
   - For $r = 10, s = 5$: **$n = 31$, $\lfloor 31/2 \rfloor = 15$, $\min |Q| = 16 > 15$**, 100% unblocked and strongly connected!

### 2.2 Positive Unconditional Theorems (Pair 1-Domination, Complete Joins, & 1-KP)

**Theorem 2.1 (Universal Pair 1-Domination / 2-Target Chvátal–Lovász, incl. digons).**
*For every finite loopless digraph $D$ and every pair $u, v \in V(D)$, there exists $Q \in \mathcal{Q}(D)$ with $\{u, v\} \subseteq N^+_D[Q]$.*

*Proof (6 lines).* If $u$ and $v$ are adjacent, WLOG $u \to v$. Let $Q_0 \in \mathcal{Q}(D - N^+_D[u] - N^+_D[v])$ (exists by Chvátal–Lovász).
- If $Q_0 \cap N^-_D(u) = \emptyset$: set $Q := Q_0 \cup \{u\}$ (independent since $N^+_D[u]$ was deleted). If $u \to v$, then $v \in N^+_D(u)$ and $N^+_D[v] \subseteq N^{++}_D[u]$, so $Q \in \mathcal{Q}(D)$ 1-dominates $\{u, v\}$. If $u, v$ are non-adjacent, add $v$ to $Q$ iff $Q \cap N^-_D(v) = \emptyset$; again $Q \in \mathcal{Q}(D)$ 1-dominates $\{u, v\}$.
- If $Q_0 \cap N^-_D(u) \neq \emptyset$: then $Q_0$ already 1-dominates $u$ (hence 2-dominates $N^+_D[u]$). Set $Q := Q_0$ if $Q_0 \cap N^-_D(v) \neq \emptyset$, else $Q := Q_0 \cup \{v\}$. Since $N^+_D[v]$ was deleted, $Q$ is independent, 1-dominates $\{u, v\}$, and 2-dominates $V(D)$. $\square$

**Theorem 2.2 (Universal $V_2$-Dominator Theorem for Complete Joins, incl. digons).**
*Let $D = D_1 \vee D_2$ be any complete join with $|V_1| \ge |V_2|$ (so $|V_2| \le \lfloor n/2 \rfloor$). If $D_{\mathrm{dom}} := \{v \in V_2 : v \to u \text{ for all } u \in V_1\}$ is nonempty, then V1D-SQK holds for every $t \in V(D)$ (with a witness $Q_2 \subseteq V_2$).*

*Proof (6 lines).*
- If $t \in V_1$: take any $Q_2 \in \mathcal{Q}(D[D_{\mathrm{dom}}])$. Then $Q_2$ 1-dominates all of $V_1$ (including $t$), 2-dominates $D_{\mathrm{dom}}$, and for every $w \in V_2 \setminus D_{\mathrm{dom}}$ there exists $u \in V_1$ with $u \to w$, so $Q_2 \to u \to w$ 2-dominates $w$. Thus $Q_2 \in \mathcal{Q}(D)$ with $|Q_2| \le |V_2| \le \lfloor n/2 \rfloor$.
- If $t \in V_2$: pick $v_0 \in D_{\mathrm{dom}}$. By Theorem 2.1 on $D_2$, there exists $Q_2 \in \mathcal{Q}(D_2)$ with $\{v_0, t\} \subseteq N^+_{D_2}[Q_2]$. Since $v_0 \to V_1$, $Q_2$ 2-dominates all of $V_1$, so $Q_2 \in \mathcal{Q}(D)$ with $t \in N^+_D[Q_2]$ and $|Q_2| \le |V_2| \le \lfloor n/2 \rfloor$. $\square$

**Theorem 2.3 (Unconditional V1D-SQK for ALL 1-KP / Out-Kernel-Perfect Digraphs, incl. digons).**
*Every finite loopless source-free out-kernel-perfect (1-KP) digraph $D$ satisfies V1D-SQK.*

*Proof (8 lines).* Let $K$ be an out-kernel of $D$. If $|K| \le \lfloor n/2 \rfloor$, then $K \in \mathcal{Q}(D)$ and $t \in V(D) = N^+_D[K]$. Otherwise $|K| \ge \lfloor n/2 \rfloor + 1$, so $|V \setminus K| \le \lfloor (n-1)/2 \rfloor \le \lfloor n/2 \rfloor$. Let $W := (V \setminus K) \cup \{t\}$ and let $K_2$ be an out-kernel of $D[W]$ (exists since $D$ is 1-KP). Then $K_2$ is independent, $t \in W = N^+_{D[W]}[K_2] \subseteq N^+_D[K_2]$, and every $v \in K \setminus \{t\}$ has an in-neighbor in $V \setminus K \subseteq N^+_{D[W]}[K_2]$, so $K_2 \in \mathcal{Q}(D)$. Finally, if $t \notin K$ then $|K_2| \le |V \setminus K| \le \lfloor n/2 \rfloor$; if $t \in K$, since $D$ is source-free and $K$ is independent, $t$ has an in-neighbor $u \in V \setminus K$, so $|K_2 \cap \{u, t\}| \le 1$ and hence $|K_2| \le |W| - 1 = |V \setminus K| \le \lfloor n/2 \rfloor$. $\square$

### 2.3 Remaining Open Classes (0 Counterexamples Found)
- **Source-Free Cographs:** Theorem 2.2 unconditionally closes all complete joins with $D_{\mathrm{dom}} \neq \emptyset$ (as well as all joins whose maximal cotree parts satisfy $|H_1| \le \lfloor n/2 \rfloor$). The remaining $D_{\mathrm{dom}} = \emptyset$ join subcase had **0 failures across 12,668 source-free cograph joins** ($n = 4..16$, max $\min|Q| = 4$) and 500 tight $(K_2^{*k} \sqcup E_r) \vee D_2$ joins (max excess $0$).
- **4-Colorable Digraphs ($\chi(D) \le 4$):** While 2-KP (dichromatic number 2) is refuted at $n = 25$, 4-colorability ($\chi \le 4$) had **0 counterexamples** across 779 exact `Fraction` LP evaluations of sink-leaf cores (minimum exact $\min_w \max_{Q \in \mathrm{V1D}} w(N^+[Q]) = 1/2$, vs $2/5$ for 5-colorable $D_{\mathrm{sink}}$) and C++17 SA on $n = 11..19$.

---

## 3. Verification Receipts

- `python3 scratch/sqk-lane-v1d-engine/verify_all.py`: **ALL 3 SUITES PASSED** (exact integer & `Fraction` arithmetic):
  - Suite 1a–1d: Verified $D_{\mathrm{sink}}(8,4)$ ($n=25$, min V1D-QK $= 13 > 12$, 2-acyclic, oriented), $D_{\mathrm{sc}}(10,5)$ ($n=31$, min $= 16 > 15$, SC, oriented, 2-acyclic), $D_{\mathrm{unb1}}(10,5)$ ($n=31$, min $= 16 > 15$, SC, 100% unblocked), and $T_5$ ($n=31$, min $= 16 > 15$) / $T_7$ ($n=42$, min $= 22 > 21$).
  - Suite 2: Verified exact primal & dual `Fraction` certificates $\mathrm{val}_{\mathrm{V1D\text{-}FSQK}}(D_9, 0) = 3/5 > 1/2$ on 9-vertex SC unblocked $D_9$.
  - Suite 3a–3c: Constructively verified Theorem 2.1 (500 digraphs), Theorem 2.2 (300 complete joins, all targets $t$), and Theorem 2.3 (123 source-free 1-KP digraphs).
- `scratch/sqk-lane-v1d-engine/test_cograph_deep.cpp`: 12,668 source-free cograph joins ($n = 4..16$), 0 failures.
- `scratch/sqk-lane-v1d-engine/probe_classes.cpp` & `probe_2kp_and_cograph.py`: 779 exact 4-colorable core LPs ($\min = 1/2$), 4-colorable SA ($n = 11..19$, 0 failures).
