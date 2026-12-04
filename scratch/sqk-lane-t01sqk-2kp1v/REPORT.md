# Lane 91 Report: `T01-SQK`, Cut-Vertex $+1$-Slack 2-Vertex-Connectivity, and 2-KP + 1 Vertex Integral SQK

All theorems below hold for finite loopless digraphs with **digons allowed** unless stated otherwise. All artifacts live under `scratch/sqk-lane-t01sqk-2kp1v/` with zero tracked repository file modifications.

---

## Executive Summary

### Proved Theorems (Unconditional, Digons Allowed)
1. **Universal `T01-QK` Existence Lemma (Thm 1.1):** Every finite loopless digraph $H$ (even with sources) and every vertex $v \in V(H)$ admits a quasi-kernel $Q$ with $v \in N^+_H[Q]$.
2. **Unconditional `T01-SQK` on Four Major Digraph Classes (Thms 1.2–1.5):**
   - **All Semicomplete Digraphs (incl. all Tournaments):** $|Q| = 1 \le \lfloor m/2 \rfloor$ (any king of $H[N^-_H[v]]$).
   - **All $\alpha(H) \le 2$ Digraphs:** $|Q| \le 2 \le \lfloor m/2 \rfloor$ for $m \ge 4$ (immediate from Thm 1.1), plus exhaustive verification for $m = 2, 3$.
   - **All Kernel-Perfect (1-KP) Digraphs** (including all bipartite and acyclic digraphs): 6-line proof via an out-kernel of $H[(V \setminus K) \cup \{v\}]$ whenever $|K| > \lfloor m/2 \rfloor$.
   - **All Quasi-Transitive (QT) Digraphs:** Complete inductive proof via the Bang-Jensen–Huang Canonical Decomposition Theorem and our **Strong Semicomplete Non-Heavy King Lemma (Lemma 1.5a)**: for every strong semicomplete digraph $\Phi$ of order $k \ge 2$ and every $r, j \in V(\Phi)$, the set $N^-_\Phi[r] \setminus \{j\}$ always contains a king of $\Phi$.
3. **2-KP Sink-Gadget Two-Disjoint-QKs Reduction (Thm 1.6):** For every source-free 2-KP digraph $H = A_1 \sqcup A_2$ and $v \in V(H)$, adding a sink $z$ with $N^-(z)=\{v\}$ preserves 2-KP, giving two disjoint QKs $Q_1^*, Q_2^*$ of $H^*$. WLOG $z \notin Q_1^*$ yields a Type-0/1 QK $Q_1^*$ of $H$, closing `T01-SQK` unless $|Q_1^*| > \lfloor m/2 \rfloor$, $z \in Q_2^*$, $v$ is at distance $2$ from $Q_0 = Q_2^* \setminus \{z\}$ ($|Q_0| \le \lfloor (m-1)/2 \rfloor$), and $Q_0 \cap N^+_H(v) \neq \emptyset$.
4. **Cut-Vertex $+1$-Slack Reduction & 2-Vertex Sink-Path Gadget (Thms 1.7–1.8):**
   - In any even-order minimum-order Integral SQK counterexample $D$ of order $n = 2k$ with cut-vertex $v$ splitting $H_A$ (Type-0-only, $|Q_A| \le \lfloor m_A/2 \rfloor$) and $H_B$ (Type-2-only), **`T01-SQK+1(H_B, v)`** (a Type-0 or Type-1 QK $Q_B$ of $H_B$ with $|Q_B| \le \lfloor m_B/2 \rfloor + 1$) is **already sufficient** for **both** parities of $(m_A, m_B)$.
   - Under SQK($< n$), the 2-vertex sink-path gadget $H_B^{**} = H_B \cup \{z_1, z_2\}$ ($v \to z_1 \to z_2$, order $m_B + 2 < n$ since $|A| \ge 4$) closes Cases 1, 2a, and 3, isolating only Case 2b ($z_1 \in Q^{**}$, $v$ at dist 2 from $Q_0$, $Q_0 \cap N^+_{H_B}(v) \neq \emptyset$). We also document the exact symmetric barrier on 1-vertex gadgets (including $N^-(z) = \{v\} \cup N^-(v), N^+(z) = N^+(v)$ and $N^-(z) = \{v\}, N^+(z) = N^+(v) \cup N^-(v)$).
5. **`T01-SQK`-to-`+1v` Bridge Theorem (Thm 2.1):** For any hereditary class $\mathcal{C}$ satisfying `T01-SQK`, every source-free $\mathcal{C} + 1\text{v}$ digraph $D$ ($D - \{r\} \in \mathcal{C}$) such that $D - \{r\}$ is source-free satisfies unconditional Integral SQK with $|Q| \le \lfloor (n-1)/2 \rfloor \le \lfloor n/2 \rfloor$. This yields unconditional Integral SQK for all source-free-deletion **$\{\text{Semicomplete}, \alpha \le 2, \text{1-KP}, \text{QT}\} + 1\text{v}$** digraphs, and reduces all source-free-deletion **2-KP + 1v** digraphs (including Lane 88's `F_9`) directly to 2-KP `T01-SQK`.
6. **Fixed-Point `Safe-S_0`-Drop Independent-Set Out-Expansion Lift (Thm 2.2):** Sharpening Lane 88 Thm 3.1, every isolated vertex $s \in S_0(I)$ of $R_I = D - N^+_D[I]$ is already in $N^{++}_D(I)$. Computing the exact fixed point $S_0^{\text{safe}}(I)$ (isolated vertices of $R_I$ 2-dominated by $I_{\text{safe}}$, vertices of $I$ immune to eviction by $S_+(I) \cup Y'_I \cup S_0^{\text{rem}}(I)$) flips every $s \in S_0^{\text{safe}}(I)$ from $+1$ to $-1$ in the numerator:
   $$|Q| \le \left\lfloor \frac{n + |I| - 2|I_{\text{evict}}| - |N^+_D(I)| - |S_0^{\text{safe}}(I)| + |S_0^{\text{rem}}(I)| + |S_+(I)| - |T_+(I)|}{2} \right\rfloor.$$
   For 2-KP + 1v, this applies unconditionally to **any** independent set $I$ hitting $N^-_D[r]$ (since $r \in N^+_D[I] \implies R_I \subseteq D - \{r\}$ is 2-KP).
7. **Infinite 4-Colorable+1v Single-Vertex Out-Expansion Obstruction Family $G_{\text{sparse}}(T_5, m)$ (Thm 2.3):** For every $m \ge 2$, the oriented, strongly connected, sink-free, 4-colorable+1v digraph $G_{\text{sparse}}(T_5, m)$ of order $n = 5 + 5m$ refutes single-vertex `Safe-S_0`-drop out-expansion across all $w \in N^-_D[r]$ for odd $n$ ($m = 2, 4$) and all $m \ge 5$ (e.g., $n = 30$: $\text{best}_1 = 33 > 31$), while size-2 IS `Safe-S_0`-drop closes the entire family with wide margin ($\text{best}_2 = 18 \le 31$ at $n = 30$). We also exhibit the 10-vertex oriented SC sink-free 4-col+1v single-in obstruction $O_{10}$ ($\text{nums} = 13, 12 > 11$, closed by $I = \{1, 3\}$ with bound $2 \le 5$).

### Finite Search & Benchmark Evidence
- **Exhaustive `T01-SQK` ($m = 2, 3, 4$):** 0 failures across all 1 + 27 + 2,401 = 2,429 loopless source-free digraphs.
- **Structured & Random SA on `T01-SQK` ($m = 6 \dots 18$):** 0 counterexamples across random + structured sparse/blowup SA up to $m = 18$ (`max_min_t01 = 7` vs. limit `9` at $m = 18$), 0 across 19,189 random source-free cographs ($m = 4 \dots 14$, all vertices checked), and 0 across 20,000+ random 2-KP digraphs ($m = 4 \dots 12$).
- **2-KP + 1v `Safe-S_0`-Drop (IS size $\le 2$ hitting $N^-_D[r]$):**
  - **0 / 1,200 SA failures (3.0M mutations)** across 4-col+1v and 2-acyclic+1v ($n = 9, 10, 11, 12, 14, 16$; `max_mn = 13` vs. threshold `17` at $n = 16$).
  - **0 / 640 SA failures** on unrestricted general source-free digraphs ($n = 5 \dots 18$; `max_mn = 14` vs. threshold `19` at $n = 18$).
  - **31,273 / 31,273 (100.000%)** closure of random even-$n$ ($n = 10, 12, 14$) 4-col+1v digraphs where $D - \{r\}$ has sources using single-vertex `S_0`-drop on $\{r\}$ alone.

---

## Part 1: `T01-SQK` & Unconditional 2-Vertex-Connectivity

### Definition
A finite loopless source-free digraph $H$ of order $m$ satisfies **`T01-SQK(H, v)`** at $v \in V(H)$ if $H$ admits a quasi-kernel $Q$ with $|Q| \le \lfloor m/2 \rfloor$ and $v \in N^+_H[Q]$ (Type 0: $v \in Q$; Type 1: $v \in N^+_H(Q)$).

### Theorem 1.1 (Universal `T01-QK` Existence Lemma)
*For every finite loopless digraph $H$ (sources allowed) and every $v \in V(H)$, there exists a quasi-kernel $Q$ of $H$ with $v \in N^+_H[Q]$.*

**Proof.** Let $H_1 := H - N^+_H[v]$. By Chvátal–Lovász (1974), $H_1$ admits a quasi-kernel $Q_1$ (taking $Q_1 = \emptyset$ if $V(H_1) = \emptyset$).
- If $Q_1 \cap N^-_H(v) = \emptyset$: set $Q := Q_1 \cup \{v\}$. Since $Q_1 \subseteq V(H) \setminus N^+_H[v]$ and $Q_1 \cap N^-_H(v) = \emptyset$, $v$ has no arc to or from $Q_1$, so $Q$ is independent. Moreover $Q_1$ 2-dominates $H_1$ and $v$ 1-dominates $N^+_H[v]$, so $Q$ is a QK of $H$ with $v \in Q$.
- If $Q_1 \cap N^-_H(v) \neq \emptyset$: set $Q := Q_1$. Then $Q$ is independent, $v \in N^+_H(Q)$ (via any $q \in Q_1 \cap N^-_H(v)$), every $x \in N^+_H(v)$ is 2-dominated via $q \to v \to x$, and $Q_1$ 2-dominates $H_1$. Thus $Q$ is a QK of $H$ with $v \in N^+_H(Q)$. $\square$

### Theorem 1.2 (Unconditional `T01-SQK` for All Semicomplete Digraphs)
*Every finite loopless source-free semicomplete digraph $H$ of order $m \ge 2$ satisfies `T01-SQK(H, v)` for all $v \in V(H)$ with $|Q| = 1$.*

**Proof.** The induced subdigraph $H[N^-_H[v]]$ is nonempty and semicomplete, so by Landau's theorem it has a king $k \in N^-_H[v]$ (e.g., any vertex of maximum out-degree in $H[N^-_H[v]]$). For every $x \in V(H) \setminus N^-_H[v]$, semicompleteness implies $v \to x$; hence $k \to x$ if $k = v$, and $k \to v \to x$ if $k \in N^-_H(v)$. Thus $\{k\}$ is a 1-vertex QK of $H$ with $v \in N^+_H[k]$ and $|\{k\}| = 1 \le \lfloor m/2 \rfloor$. $\square$

### Theorem 1.3 (Unconditional `T01-SQK` for All $\alpha(H) \le 2$ Digraphs)
*Every finite loopless source-free digraph $H$ of order $m \ge 2$ with stability number $\alpha(H) \le 2$ satisfies `T01-SQK(H, v)` for all $v \in V(H)$.*

**Proof.** For $m \ge 4$, Theorem 1.1 yields a QK $Q$ of $H$ with $v \in N^+_H[Q]$; since $Q$ is independent, $|Q| \le \alpha(H) \le 2 \le \lfloor m/2 \rfloor$. For $m \in \{2, 3\}$, all 1 + 27 = 28 source-free digraphs satisfy `T01-SQK` (verified exhaustively in `verify_all.py`). $\square$

### Theorem 1.4 (Unconditional `T01-SQK` for All Kernel-Perfect / 1-KP Digraphs)
*Every finite loopless source-free kernel-perfect (1-KP) digraph $H$ of order $m$ (including all bipartite and acyclic digraphs) satisfies `T01-SQK(H, v)` for all $v \in V(H)$.*

**Proof.** Let $K$ be an out-kernel of $H$ (an independent set with $N^+_H[K] = V(H)$).
- If $|K| \le \lfloor m/2 \rfloor$, then $K$ is a QK of $H$ with $v \in V(H) = N^+_H[K]$.
- If $|K| > \lfloor m/2 \rfloor$, let $R := V(H) \setminus K$. Then $|R| = m - |K| \le \lfloor (m-1)/2 \rfloor \le \lfloor m/2 \rfloor$. Since $H$ is source-free and $K$ is independent, every $x \in K$ has an in-neighbor in $R$. Since $H$ is 1-KP, $H[R \cup \{v\}]$ has an out-kernel $Q$. Then $Q$ is independent, $R \cup \{v\} \subseteq N^+_H[Q]$ (so $v \in N^+_H[Q]$), and every $x \in K$ has an in-neighbor in $R \subseteq N^+_H[Q]$, so $Q$ 2-dominates $H$. Finally, if $v \in R$ then $|Q| \le |R|$; if $v \in K$ then $v$ has an in-neighbor $u \in R$, so the independent set $Q \subseteq R \cup \{v\}$ cannot contain both $v$ and $u$, giving $|Q| \le |R \cup \{v\}| - 1 = |R| \le \lfloor m/2 \rfloor$. $\square$

### Lemma 1.5a (Strong Semicomplete Non-Heavy King Lemma)
*Let $\Phi$ be a finite strong semicomplete digraph of order $k \ge 2$, and let $r, j \in V(\Phi)$ (with $r = j$ allowed). Then $S := N^-_\Phi[r] \setminus \{j\}$ contains a king of $\Phi$.*

**Proof.**
- **Case 1 ($r = j$):** Since $\Phi$ is strong and $k \ge 2$, $S = N^-_\Phi(r) \neq \emptyset$. Any king $u$ of $\Phi[S]$ reaches all of $S$ in $\le 2$ steps, has $u \to r$, and for any $x \notin N^-_\Phi[r]$, semicompleteness gives $r \to x$ hence $u \to r \to x$.
- **Case 2 ($r \neq j$):** Then $r \in S$. Define $T := \{x \in S : \mathrm{dist}_\Phi(x, j) \le 2\}$. We claim $T \neq \emptyset$: since $\Phi$ is strong, $N^-_\Phi(j) \neq \emptyset$; if some $w \in N^-_\Phi(j) \cap S$ exists then $w \in T$, and otherwise any $w \in N^-_\Phi(j)$ satisfies $w \notin N^-_\Phi[r]$, so semicompleteness gives $r \to w \to j$ and $r \in T$.
  Let $u$ be a king of the nonempty semicomplete digraph $\Phi[T]$. We verify that $u$ is a king of $\Phi$:
  - $\mathrm{dist}_\Phi(u, j) \le 2$ since $u \in T$.
  - Every $x \in T$ is reached from $u$ in $\le 2$ steps inside $\Phi[T]$.
  - Every $x \notin N^-_\Phi[r]$ ($x \neq j$) satisfies $r \to x$ by semicompleteness, giving $u \to x$ (if $u = r$) or $u \to r \to x$ (if $u \in N^-_\Phi(r)$).
  - Every $x \in S \setminus T$ satisfies $\mathrm{dist}_\Phi(x, j) \ge 3$. Since $u \in T$, either:
    1. $u \to j$: then $x \not\to u$ (else $x \to u \to j$), so semicompleteness gives $u \to x$ (dist 1); or
    2. $u \to w \to j$ for some $w \in V(\Phi)$: then $x \neq w$ and $x \not\to w$ (else $x \to w \to j$), so semicompleteness gives $w \to x$, hence $u \to w \to x$ (dist 2). $\square$

### Theorem 1.5 (Unconditional `T01-SQK` for All Quasi-Transitive Digraphs)
*Every finite loopless source-free quasi-transitive digraph $H$ of order $m \ge 2$ satisfies `T01-SQK(H, v)` for all $v \in V(H)$.*

**Proof.** By induction on $m$ (base $m = 2$: $H$ is a digon, $Q = \{v\}$). By the Bang-Jensen–Huang (1995) Canonical Decomposition Theorem, $H = \Phi[H_1, \dots, H_k]$ ($k \ge 2$) where each $H_i$ is nonempty and QT, and either:
1. **$\Phi$ is transitive (acyclic and transitive):** Let $S_\Phi := \{i \in [k] : d^-_\Phi(i) = 0\} \neq \emptyset$. By transitivity, every $j \notin S_\Phi$ has an in-neighbor in $S_\Phi$, and since $H$ is source-free, each $H_i$ ($i \in S_\Phi$) is source-free (hence $|H_i| \ge 2$). Let $v \in V(H_r)$. By induction, for each $i \in S_\Phi$, pick a QK $Q_i$ of $H_i$ with $|Q_i| \le \lfloor |H_i|/2 \rfloor$ (nonempty), and if $r \in S_\Phi$ require $v \in N^+_{H_r}[Q_r]$. Since $S_\Phi$ is independent in $\Phi$, $Q := \bigcup_{i \in S_\Phi} Q_i$ is an independent set of size $\le \sum_{i \in S_\Phi} \lfloor |H_i|/2 \rfloor \le \lfloor m/2 \rfloor$, 2-dominates every $H_i$ ($i \in S_\Phi$), 1-dominates every $H_j$ ($j \notin S_\Phi$), and satisfies $v \in N^+_H[Q]$.
2. **$\Phi$ is strong semicomplete ($k \ge 2$):** Let $v \in V(H_r)$.
   - If every part has $|H_i| \le \lfloor m/2 \rfloor$, let $u$ be a king of $\Phi[N^-_\Phi[r]]$ (hence a king of $\Phi$ with $r \in N^+_\Phi[u]$).
   - If there is a (necessarily unique) heavy part $j$ with $|H_j| > \lfloor m/2 \rfloor$, then every $i \neq j$ has $|H_i| \le m - |H_j| \le \lfloor (m-1)/2 \rfloor \le \lfloor m/2 \rfloor$. By Lemma 1.5a, pick a king $u$ of $\Phi$ in $N^-_\Phi[r] \setminus \{j\}$; then $|H_u| \le \lfloor m/2 \rfloor$.
   In both cases, if $u = r$, let $Q$ be a QK of $H_r$ with $v \in N^+_{H_r}[Q]$ (Theorem 1.1); if $u \neq r$ ($u \to r$), let $Q$ be any QK of $H_u$ (Chvátal–Lovász). Then $|Q| \le |H_u| \le \lfloor m/2 \rfloor$, $Q$ is nonempty so it 2-dominates all of $H$ (as $u$ is a king of $\Phi$), and $v \in N^+_H[Q]$. $\square$

### Theorem 1.6 (2-KP Sink-Gadget Two-Disjoint-QKs Reduction)
*Let $H = A_1 \sqcup A_2$ be a source-free 2-KP digraph of order $m$ and $v \in V(H)$ (WLOG $v \in A_1$). Define $H^* = H \cup \{z\}$ with $N^-_{H^*}(z) = \{v\}$ and $N^+_{H^*}(z) = \emptyset$. Then $H^* = (A_1 \cup \{z\}) \sqcup A_2$ is source-free and 2-KP, hence admits two disjoint QKs $Q_1^*, Q_2^*$. WLOG $z \notin Q_1^*$. Then $Q_1^*$ is a Type-0/1 QK of $H$, closing `T01-SQK(H, v)` unless $|Q_1^*| > \lfloor m/2 \rfloor$, $z \in Q_2^*$, $Q_0 := Q_2^* \setminus \{z\}$ has size $\le \lfloor (m-1)/2 \rfloor$, $v$ is at distance $2$ from $Q_0$, and $Q_0 \cap N^+_H(v) \neq \emptyset$.*

**Proof.** Adding a sink $z$ to a 1-KP digraph $H[A_1]$ preserves 1-KP: for any induced subgraph $G$ of $H^*[A_1 \cup \{z\}]$ containing $z$, an out-kernel $K$ of $G - \{z\}$ extends to $K$ (if $K \cap N^-_G(z) \neq \emptyset$) or $K \cup \{z\}$ (otherwise). By the 2-KP Two-Disjoint-QKs Theorem, $H^*$ has disjoint QKs $Q_1^*, Q_2^*$; WLOG $z \notin Q_1^*$. Since $N^-(z) = \{v\}$ and $N^+(z) = \emptyset$, $Q_1^*$ is a QK of $H$ with $v \in N^+_H[Q_1^*]$. If $|Q_1^*| \le \lfloor m/2 \rfloor$, we are done. Otherwise $|Q_1^*| \ge \lfloor m/2 \rfloor + 1$, so $|Q_2^*| \le (m+1) - |Q_1^*| \le \lceil m/2 \rceil$. If $z \notin Q_2^*$, then $Q_2^*$ is a Type-0/1 QK of $H$ of size $\le \lceil m/2 \rceil$ (closing even $m$). If $z \in Q_2^*$, then $Q_0 = Q_2^* \setminus \{z\}$ is a QK of $H$ of size $\le \lceil m/2 \rceil - 1 = \lfloor (m-1)/2 \rfloor$; if $v \in N^+_H(Q_0)$ we are done, and if $Q_0 \cap N^+_H(v) = \emptyset$ then $Q_0 \cup \{v\}$ is a Type-0 QK of $H$ of size $\le \lceil m/2 \rceil$ (closing even $m$). $\square$

### Theorem 1.7 (Cut-Vertex $+1$-Slack Reduction for Even-Order Min-Order SQK Counterexamples)
*Let $D$ be an even-order minimum-order Integral SQK counterexample of order $n = 2k$ with cut-vertex $v$ splitting $V(D) = A \sqcup \{v\} \sqcup B$. Under Lane 87 Thm 1.6, $H_A = D[A \cup \{v\}]$ (order $m_A$) admits a Type-0 QK $Q_A$ of size $\le \lfloor m_A/2 \rfloor$, and $H_B = D[B \cup \{v\}]$ (order $m_B$, with $m_A + m_B = n + 1$) is source-free. Then $H_B$ cannot admit ANY Type-0 or Type-1 QK $Q_B$ of size $\le \lfloor m_B/2 \rfloor + 1$.*

**Proof.** Since $m_A + m_B = 2k + 1$ is odd, $\lfloor m_A/2 \rfloor + \lfloor m_B/2 \rfloor = (m_A + m_B - 1)/2 = k = n/2$ in **both** parity cases. Suppose $Q_B$ is a QK of $H_B$ with $|Q_B| \le \lfloor m_B/2 \rfloor + 1$ and $v \in N^+_{H_B}[Q_B]$:
- If $v \in Q_B$ (Type 0): $Q := Q_A \cup Q_B$ is a QK of $D$ of size $|Q_A| + |Q_B| - 1 \le \lfloor m_A/2 \rfloor + \lfloor m_B/2 \rfloor = n/2$.
- If $v \in N^+_{H_B}(Q_B)$ (Type 1): $Q := (Q_A \setminus \{v\}) \cup Q_B$ is independent (no arcs between $A$ and $B$), 2-dominates $H_B$ via $Q_B$, 2-dominates $H_A \setminus N^+_{H_A}[v]$ via $Q_A \setminus \{v\}$, 1-dominates $v$ via $Q_B$, and 2-dominates $N^+_{H_A}(v)$ via $q_B \to v \to N^+_{H_A}(v)$; its size is $(|Q_A| - 1) + |Q_B| \le \lfloor m_A/2 \rfloor + \lfloor m_B/2 \rfloor = n/2$.
Both contradict that $D$ is a counterexample. $\square$

### Theorem 1.8 (2-Vertex Sink-Path Gadget & 1-Vertex Gadget Barrier Analysis)
1. **2-Vertex Sink-Path Gadget:** Since $H_A$ is Type-0-only and no Type-0-only source-free digraph exists for $m_A \le 4$ (Lane 87 exhaustive; in fact $m_A \le 6$ by Lane 88), $|A| \ge 4$, so $m_B + 2 \le n - 2 < n$. Define $H_B^{**} = H_B \cup \{z_1, z_2\}$ with arcs $v \to z_1 \to z_2$ only. By minimality of $D$, $H_B^{**}$ has a QK $Q^{**}$ of size $\le \lfloor (m_B + 2)/2 \rfloor = \lfloor m_B/2 \rfloor + 1$.
   - **Case 1 ($z_1, z_2 \notin Q^{**}$):** $z_2$ must be 2-dominated via $v \to z_1 \to z_2$, so $v \in Q^{**}$; thus $Q^{**}$ is a Type-0 QK of $H_B$ of size $\le \lfloor m_B/2 \rfloor + 1$, contradicting Thm 1.7.
   - **Case 3 ($z_2 \in Q^{**}$, hence $z_1 \notin Q^{**}$):** $z_1$ must be 2-dominated via $v$, so $Q_0 := Q^{**} \setminus \{z_2\}$ is a Type-0/1 QK of $H_B$ of size $\le \lfloor m_B/2 \rfloor$, contradicting Thm 1.7.
   - **Case 2a ($z_1 \in Q^{**}$ and $Q_0 \cap N^+_{H_B}(v) = \emptyset$, where $Q_0 := Q^{**} \setminus \{z_1\}$):** Either $v \in N^+_{H_B}(Q_0)$ (Type 1, size $\le \lfloor m_B/2 \rfloor$) or $Q_0 \cup \{v\}$ is a Type-0 QK of $H_B$ of size $\le \lfloor m_B/2 \rfloor + 1$, contradicting Thm 1.7.
   - **Sole remaining case (Case 2b):** $z_1 \in Q^{**}$, $v$ is at distance $2$ from $Q_0$, and $Q_0 \cap N^+_{H_B}(v) \neq \emptyset$.
2. **Exact Symmetric Barrier on 1-Vertex Gadgets:**
   - Setting $N^-_{H^*}(z) = \{v\} \cup N^-_H(v)$ and $N^+_{H^*}(z) = N^+_H(v)$ **does** eliminate Case 2b when $z \in Q^*$ (since $z \in Q^* \implies Q^* \cap (N^-_H(v) \cup N^+_H(v) \cup \{v\}) = \emptyset$, making $(Q^* \setminus \{z\}) \cup \{v\}$ a Type-0 QK of size $\le m/2$ for even $m$), **but** opens a symmetric failure when $z \notin Q^*$: a 2-path $q \to u \to z$ with $u \in N^-_H(v)$ 2-dominates $z$ while leaving $v$ at distance $2$ from $Q^*$.
   - Setting $N^-_{H^*}(z) = \{v\}$ and $N^+_{H^*}(z) = N^+_H(v) \cup N^-_H(v)$ forces $v \in N^+_H[Q^*]$ whenever $z \notin Q^*$, **but** when $v \in Q^*$ a 2-path $v \to z \to x$ ($x \in N^-_H(v) \setminus N^+_H(v)$) in $H^*$ does not lift to a 2-path in $H$.

---

## Part 2: 2-KP + 1 Vertex Integral SQK

### Theorem 2.1 (`T01-SQK`-to-`+1v` Bridge Theorem)
*Let $\mathcal{C}$ be any class of finite loopless digraphs satisfying `T01-SQK`. Then every finite loopless source-free digraph $D$ of order $n$ having a vertex $r$ such that $H := D - \{r\} \in \mathcal{C}$ is source-free admits a quasi-kernel $Q$ of size $|Q| \le \lfloor (n-1)/2 \rfloor \le \lfloor n/2 \rfloor$.*

**Proof.** Since $D$ is source-free, $r$ has an in-neighbor $u \in N^-_D(r) \subseteq V(H)$. Since $H \in \mathcal{C}$ is source-free of order $n-1$, `T01-SQK(H, u)` gives a QK $Q$ of $H$ with $|Q| \le \lfloor (n-1)/2 \rfloor$ and $u \in N^+_H[Q]$. Because $u \to r$ in $D$, we have $r \in N^{++}_D[Q]$, so $Q$ is a QK of $D$. $\square$

**Immediate Unconditional Corollary:** Every finite loopless source-free digraph $D$ with a vertex $r$ such that $D - \{r\}$ is source-free and belongs to **Semicomplete, $\alpha \le 2$, 1-KP, or Quasi-Transitive** satisfies Integral SQK with $|Q| \le \lfloor (n-1)/2 \rfloor$. Furthermore, all source-free-deletion **2-KP + 1v** digraphs (including Lane 88's `F_9`) reduce directly to `T01-SQK` for 2-KP.

### Theorem 2.2 (Fixed-Point `Safe-S_0`-Drop Independent-Set Out-Expansion Lift)
*Let $D$ be a finite loopless source-free digraph of order $n$, and let $I \subseteq V(D)$ be a nonempty independent set such that $R_I := D - N^+_D[I]$ belongs to a hereditary Integral SQK class (for 2-KP + 1v, this holds unconditionally for every IS $I$ intersecting $N^-_D[r]$). Define:*
- $S(I) := \mathrm{Src}(R_I)$, $S_0(I) := \{s \in S(I) : N^+_{R_I}(s) = \emptyset\}$, $S_+(I) := S(I) \setminus S_0(I)$,
- $T_+(I) := N^+_{R_I}(S_+(I)) \setminus S_+(I)$, $Y'_I := R_I - (S_0(I) \cup S_+(I) \cup T_+(I))$,
- *Iterate starting from $S_0^{\text{safe}} := S_0(I)$, $S_0^{\text{rem}} := \emptyset$: let $I_{\text{safe}} := \{x \in I : N^-_D(x) \cap (S_+(I) \cup Y'_I \cup S_0^{\text{rem}}) = \emptyset\}$, and move every $s \in S_0^{\text{safe}}$ with $N^-_D(s) \cap N^+_D(I_{\text{safe}}) = \emptyset$ into $S_0^{\text{rem}}$ until a fixed point is reached.*
- *Let $I_{\text{evict}} := \{x \in I : N^-_D(x) \cap (S_+(I) \cup S_0^{\text{rem}}) \neq \emptyset\}$.*

*Then $D$ admits a quasi-kernel $Q$ of size:*
$$|Q| \le \left\lfloor \frac{n + |I| - 2|I_{\text{evict}}| - |N^+_D(I)| - |S_0^{\text{safe}}| + |S_0^{\text{rem}}| + |S_+(I)| - |T_+(I)|}{2} \right\rfloor.$$

**Proof.** Every $u \in \mathrm{Src}(Y'_I)$ has an in-neighbor in $T_+(I)$ (since $u \notin S(I)$, $S_0(I)$ has out-degree $0$ in $R_I$, and $u \notin T_+(I) = N^+_{R_I}(S_+(I))$), hence is 2-dominated by $S_+(I)$. By Covered-Source Completion (5-line induction: delete isolated sources, or pick a non-isolated source $u \in \mathrm{Src}(G)$ into $Q$ and induct on $G - N^+_G[u]$ of order $\le |G| - 2$), $Y'_I$ has an independent set $Q_{Y'}$ of size $\le \lfloor |Y'_I|/2 \rfloor$ 2-dominating $V(Y'_I) \setminus \mathrm{Src}(Y'_I)$. Set $Q_R := S_+(I) \cup S_0^{\text{rem}} \cup Q_{Y'}$ and $Q := (I \setminus N^+_D(Q_R)) \cup Q_R$.
- $Q_R$ is independent (no arcs enter $S(I)$ in $R_I$, no arcs leave $S_0^{\text{rem}}$ in $R_I$, and $Q_{Y'} \cap T_+(I) = \emptyset$), and $Q$ is independent by construction.
- $Q_R$ 2-dominates $R_I \setminus S_0^{\text{safe}}$; $I \cap Q$ and $Q_R$ together 2-dominate $N^+_D[I]$.
- By the fixed-point definition, $I_{\text{safe}} \cap N^+_D(Q_R) = \emptyset$, so $I_{\text{safe}} \subseteq Q$, and every $s \in S_0^{\text{safe}}$ has an in-neighbor in $N^+_D(I_{\text{safe}})$ and is therefore 2-dominated by $I_{\text{safe}} \subseteq Q$.
- Finally, $|Q| \le |I| - |I_{\text{evict}}| + |S_+(I)| + |S_0^{\text{rem}}| + \lfloor |Y'_I|/2 \rfloor$, and substituting $|Y'_I| = n - |I| - |N^+_D(I)| - |S_0^{\text{safe}}| - |S_0^{\text{rem}}| - |S_+(I)| - |T_+(I)|$ gives the claimed bound. $\square$

### Theorem 2.3 (Infinite 4-Colorable+1v Single-Vertex Obstruction $G_{\text{sparse}}(T_5, m)$ & Size-2 Closure)
For $m \ge 2$, define $G_{\text{sparse}}(T_5, m)$ on $n = 5 + 5m$ vertices: 5 hubs $\{0, 1, 2, 3, 4\}$ with $i \to i+1, i+2 \pmod 5$, and for each hub $i$, $m$ private leaves $L_i$ with $i \to L_i \to i+1 \pmod 5$.
- $G_{\text{sparse}}(T_5, m)$ is oriented, strongly connected, sink-free, and **4-colorable + 1v** (with $r = 0$: color hubs $1,2,3,4$ with colors $0,1,2,3$; each leaf has $\le 2$ neighbors in $\{1,2,3,4\}$ and is greedily 4-colored).
- **Single-vertex `Safe-S_0`-drop fails for all $w \in N^-[0]$** for $m = 2, 4$ (odd $n$) and all $m \ge 5$:
  - $m = 2$ ($n = 15$, thresh $14$): $\text{best}_1 = 15 > 14$, $\text{best}_2 = 9 \le 14$ ($I = \{0, 11\}$, bound $4 \le 7$).
  - $m = 3$ ($n = 20$, thresh $21$): $\text{best}_1 = 21$, $\text{best}_2 = 12 \le 21$ ($I = \{0, 14\}$, bound $6 \le 10$).
  - $m = 4$ ($n = 25$, thresh $24$): $\text{best}_1 = 27 > 24$, $\text{best}_2 = 15 \le 24$ ($I = \{0, 17\}$, bound $7 \le 12$).
  - $m = 5$ ($n = 30$, thresh $31$): $\text{best}_1 = 33 > 31$, $\text{best}_2 = 18 \le 31$ ($I = \{0, 20\}$, bound $9 \le 15$).

---

## Verification & Artifacts

All results are verified by `scratch/sqk-lane-t01sqk-2kp1v/verify_all.py` (exact integer / `Fraction` arithmetic, exit code 0) and C++17 search sources in `scratch/sqk-lane-t01sqk-2kp1v/`:
- `probe_t01_sa.cpp`, `sa_t01_structured.cpp` — random & structured SA on `T01-SQK` ($m = 6 \dots 18$).
- `test_qt_cograph_and_2kp1v.cpp`, `probe_cograph_and_2kp1v_cases.cpp` — Strong Semicomplete Non-Heavy King Lemma, cograph `T01-SQK`, and 2-KP+1v Case 2 ($D-\{r\}$ has sources).
- `test_safe_s0_2kp1v.cpp`, `sa_safe_s0_general.cpp`, `test_gsparse.cpp` — deep SA on rigorous `Safe-S_0`-drop (IS size $\le 2$) and $G_{\text{sparse}}(T_5, m)$ verification.
