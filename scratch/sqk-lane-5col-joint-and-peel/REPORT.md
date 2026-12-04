# Lane 114: 5-Colorable Integral SQK, 2-Disjoint-QK $N^+$-Cover, Iterated Shift-Absorption, Peeling Closures & Sharp Structural Barriers

**Scope:** All finite loopless source-free digraphs $D = (V, A)$ (arbitrary digons and arbitrary sinks allowed unless explicitly stated). All artifacts live under `scratch/sqk-lane-5col-joint-and-peel/`; zero tracked repository files were modified.

---

## 1. Executive Summary

### Proved Unconditional Theorems (Arbitrary Digons & Sinks Allowed)
1. **Theorem 1 — Symmetric Two-Sided OKP-Shift, Iterated Shift + Absorption, and Bipartite Odd-Cycle-Free Absorption:**
   - **Lemma 1.1 (Symmetric OKP-to-OKP Shift):** For any OKP subsets $A_1, A_2 \subseteq V(D)$, both the **In-Shift** $\tilde{A}_1 := A_1 \cup (A_2 \setminus N^+(A_1))$ and the **Out-Shift** $\hat{A}_1 := A_1 \cup (A_2 \setminus N^-(A_1))$ are unconditionally OKP (shrinking $A_2$ to $A_2 \cap N^+(A_1)$ or $A_2 \cap N^-(A_1)$).
   - **Theorem 1.2 (Iterated Shift + Absorption):** Alternating Lemma 1.1 (in either direction) with Lane 112 Theorem A (Simultaneous Two-Sided IS Absorption) preserves the 2-OKP + IS invariant. Whenever the fixed point $I^{(\infty)}$ leaves $D - I^{(\infty)}$ source-free (Case 1), Lane 109 Theorem 1 yields **Two Disjoint QKs & Full Integral SQK** ($|Q| \le \lfloor n/2 \rfloor$); whenever $I^{(\infty)} = \emptyset$, Lane 104 Theorem 2 yields a **2-Disjoint-QK $N^+$-Cover, Two Disjoint QKs, and Arbitrary-Sink Integral SQK**. Strictly stronger than 1-step Theorem A (witness `W12_iter`, $n = 12$: 15/15 Case-2 under 1-step Theorem A, 4/15 closed by Iterated Shift + Absorption).
   - **Theorem 1.3 (Bipartite Odd-Cycle-Free Absorption):** For bipartite $A_1 = C_1 \sqcup C_2$ and $r \notin A_1$, if $D[C_1 \cup C_2]$ contains no directed path from $N^+(r) \cap C_1$ to $N^-(r) \cap C_2$ and none from $N^+(r) \cap C_2$ to $N^-(r) \cap C_1$, then $D[C_1 \cup C_2 \cup \{r\}]$ has no odd directed cycles and is therefore OKP by Richardson's Theorem (1953). This strictly generalizes Lane 112 Corollary A.2 ($\min(d^-(r), d^+(r)) \le 2$) for 4-colorable + 1v digraphs to arbitrary vertex degrees.

2. **Theorem 2 — Engine 1A ($D - N^+[I]$ 2-OKP Peeling + $I$-Seeding) Integral SQK Theorem:**
   - For any source-free 2-OKP + IS digraph $D = A_1 \sqcup A_2 \sqcup I$, let $D' := D - N^+[I]$ (which is 2-OKP), iteratively peel sources of $D'$ into $D' = K_0 \sqcup A_0 \sqcup H'$ ($K_0$ independent, $A_0 = N^+_{D'}(K_0)$, $H'$ source-free 2-OKP), and take a Lane 104 Theorem 2 2-disjoint-QK $N^+$-cover $(P_1, P_2)$ of $H'$. Then both
     $$Q_1 := (I \setminus N^+(K_0 \cup P_1)) \cup K_0 \cup P_1, \qquad Q_2 := (I \setminus N^+(K_0 \cup P_2)) \cup K_0 \cup P_2$$
     are **unconditionally valid QKs of $D$** satisfying
     $$|Q_1| + |Q_2| \le n + \bigl(|I| - |N^+(I)|\bigr) + \bigl(|K_0| - |A_0|\bigr) - |I \cap N^+(K_0 \cup P_1)| - |I \cap N^+(K_0 \cup P_2)|.$$
   - **Corollary 2A:** Whenever $D - N^+[I]$ is source-free ($K_0 = \emptyset$) and $|N^+(I)| \ge |I|$ (even in All-Case-2!), $\min(|Q_1|, |Q_2|) \le \lfloor n/2 \rfloor$.

3. **Theorem 3 — Exact Structural Barriers for 2-Disjoint-QK $N^+$-Cover:**
   - **Theorem 3A (Sharp `2-OKP + IS` Barrier):** $P_7$ ($n = 7$) is **Case-1 2-Acyclic + 1v** (hence Case-1 2-OKP + IS) with **0** 2-Disjoint-QK $N^+$-Covers; $P_7^+$ ($n = 14$) is **Case-2 2-Acyclic + 1v** (hence Case-2 2-OKP + IS) with **0** pairs of Disjoint QKs. Therefore, no proof that uses only the `2-OKP + IS` hypothesis (ignoring 5-colorability) can prove Case-2 Two Disjoint QKs or Case-1 2-Disjoint-QK $N^+$-Cover.
   - **Theorem 3B (Exact Complete $k$-Partite Color-Class $N^+$-Cover Threshold $k \le 6$, Digons Allowed):** Every finite loopless complete $k$-partite digraph ($k \le 6$, digons allowed) admits a pair of distinct parts $\{C_i, C_j\}$ with $N^+[C_i] \cup N^+[C_j] = V(D)$ (sharp at $k = 7$ via $P_7$). This explains why $P_7$-style tournament obstructions cannot occur at $\chi \le 6$.

### Sharp Refutations (Exact Verified Witnesses)
- **Refutation of Unrestricted Engine 1A Best-of-5 (`H5(m)`):** The $\mathbb{Z}_5$-symmetric sink-free oriented strongly connected All-Case-2 5-colorable family $H_5(m)$ ($n = 5m$, $m \ge 5$) yields $|Q_1| = |Q_2| = 3m - 2 > \lfloor 5m/2 \rfloor$ across all 5 color classes ($n = 25$: $13 > 12$), proving that naive $D - N^+[I]$ peeling fails without prior absorption (Theorem A closes $H_5(m)$ immediately as 2-OKP).
- **Refutation of Minimal-QK Disjoint-Partner Heuristic (`W7_minqk`, $n = 7$, oriented 5-colorable):** Inclusion-minimal QK $Q_1 = \{2, 5, 6\}$ has **0** disjoint QKs in $D - Q_1$ (while $D$ admits 4 valid 2-disjoint-QK $N^+$-covers).
- **Smaller Fixed-$Q_1^*$ Refutation (`W6_q1`, $n = 6$, oriented 5-colorable):** Strictly smaller than Lane 112's `D8` ($n = 8$): Lane 109's $Q_1^* = \{1, 2, 5\}$ has **0** disjoint QKs in $D - Q_1^*$, whereas $\{1, 4\}, \{2, 5\}$ is a valid 2-disjoint-QK $N^+$-cover (taking $4 \in I$ before $U$).
- **Boundary of Iterated Shift + Absorption & Fixed-Choice Algorithm J1:** SA finds a 15/15 Iterated-Shift-irreducible 5-colorable digraph at $n = 14$, and drives Algorithm J1 ($I$-seed + peeling $Q_1$ paired with Lane 109 $Q_1^*$ on $D - Q_1$) down to 1/15 succeeding choices at $n = 14$ (so a 2-copy color-shifted disjoint union refutes fixed-coloring 15-choice J1).

### Finite Search Evidence (Not Proof)
- **0 counterexamples** to **2-Disjoint-QK $N^+$-Cover** across:
  - **690,000+** SA evaluations on **6-colorable** digraphs ($n = 6 \dots 12$, oriented & digons; sanity-checked on $k = 7, n = 7$, which finds $P_7$ in 1,660 evals),
  - **690,000+** SA evaluations on **5-colorable** digraphs ($n = 5 \dots 10$, oriented & digons),
  - **256,000+** SA evaluations on complete 5- and 6-partite tournaments ($K_{2^5}, K_{3^5}, K_{2^6}, K_{3^6}$),
  - **480 / 480** random orientations of $KG(7,2)$ ($n = 21$), $C_5 \boxtimes C_5$ ($n = 25$), and Mycielski(Grötzsch) ($n = 23$).

---

## 2. Complete Proofs

### Proof of Theorem 1 (Symmetric OKP-to-OKP Shift, Iterated Shift + Absorption, and Bipartite Odd-Cycle-Free Absorption)

**Lemma 1.1 (Symmetric Two-Sided OKP-to-OKP Shift).** Let $A_1, A_2 \subseteq V(D)$ be disjoint subsets such that $D[A_1]$ and $D[A_2]$ are OKP.
1. (*In-Shift*) Let $X^{\mathrm{in}} := A_2 \setminus N^+(A_1)$. Then $D[A_1 \cup X^{\mathrm{in}}]$ is OKP.
2. (*Out-Shift*) Let $X^{\mathrm{out}} := A_2 \setminus N^-(A_1)$. Then $D[A_1 \cup X^{\mathrm{out}}]$ is OKP.

*Proof.*
1. (Standard, as in Lane 104): For any $S \subseteq A_1 \cup X^{\mathrm{in}}$, set $S_X := S \cap X^{\mathrm{in}}$ and $S_1 := S \cap A_1$. Let $K_X$ be an out-kernel of $D[S_X]$ (exists since $S_X \subseteq A_2$ is OKP), and let $K_1$ be an out-kernel of $D[S_1 \setminus N^+(K_X)]$ (exists since $S_1 \subseteq A_1$ is OKP). Then $K_X \cup K_1$ is independent (no arcs from $K_X$ to $K_1$ by definition of $S_1 \setminus N^+(K_X)$, and no arcs from $K_1 \subseteq A_1$ to $K_X \subseteq X^{\mathrm{in}}$ since $X^{\mathrm{in}} \cap N^+(A_1) = \emptyset$) and 1-dominates $S_X$ (via $K_X$), $S_1 \cap N^+(K_X)$ (via $K_X$), and $S_1 \setminus N^+(K_X)$ (via $K_1$).
2. (*Out-Shift*): For any $S \subseteq A_1 \cup X^{\mathrm{out}}$, set $S_1 := S \cap A_1$ and $S_X := S \cap X^{\mathrm{out}}$. Let $K_1$ be an out-kernel of $D[S_1]$ (exists since $S_1 \subseteq A_1$ is OKP), and let $K_X$ be an out-kernel of $D[S_X \setminus N^+(K_1)]$ (exists since $S_X \subseteq A_2$ is OKP). Then $K_1 \cup K_X$ is independent (no arcs from $K_1$ to $K_X$ by definition of $S_X \setminus N^+(K_1)$, and no arcs from $K_X \subseteq X^{\mathrm{out}}$ to $K_1 \subseteq A_1$ since $X^{\mathrm{out}} \cap N^-(A_1) = \emptyset$) and 1-dominates $S_1$ (via $K_1$), $S_X \cap N^+(K_1)$ (via $K_1$), and $S_X \setminus N^+(K_1)$ (via $K_X$). $\square$

**Theorem 1.2 (Iterated Shift + Absorption).** Given a 2-OKP + IS partition $V(D) = A_1 \sqcup A_2 \sqcup I$, alternating Lemma 1.1 (moving $X^{\mathrm{in}}$ or $X^{\mathrm{out}}$ from $A_2$ to $A_1$, or symmetrically from $A_1$ to $A_2$) with Lane 112 Theorem A (Simultaneous Two-Sided IS Absorption of $Z_j^{\mathrm{in}}, Z_j^{\mathrm{out}} \subseteq I$ into $A_j$) produces a sequence of 2-OKP + IS partitions $(A_1^{(t)}, A_2^{(t)}, I^{(t)})$ with $I^{(0)} \supseteq I^{(1)} \supseteq \dots \supseteq I^{(\infty)}$. By Lemma 1.1 and Lane 112 Theorem A, both $A_1^{(t)}$ and $A_2^{(t)}$ remain OKP at every step. If $D - I^{(\infty)}$ is source-free, Lane 109 Theorem 1 produces two disjoint QKs (hence $|Q| \le \lfloor n/2 \rfloor$); if $I^{(\infty)} = \emptyset$, Lane 104 Theorem 2 produces a 2-disjoint-QK $N^+$-cover, two disjoint QKs, and arbitrary-sink Integral SQK. $\square$

**Theorem 1.3 (Bipartite Odd-Cycle-Free Absorption).** Let $A_1 = C_1 \sqcup C_2$ be a bipartite induced subdigraph of $D$ (arbitrary digons allowed), and let $r \in V(D) \setminus A_1$. Suppose $D[A_1]$ contains no directed path from $N^+(r) \cap C_1$ to $N^-(r) \cap C_2$, and no directed path from $N^+(r) \cap C_2$ to $N^-(r) \cap C_1$. Then $D[A_1 \cup \{r\}]$ has no odd directed cycles, and is therefore OKP.

*Proof.* Every directed cycle in $D[A_1]$ alternates between $C_1$ and $C_2$ and hence has even length. Any directed cycle $C$ in $D[A_1 \cup \{r\}]$ not contained in $D[A_1]$ must pass through $r$, so $C = (r \to u_1 \to u_2 \to \dots \to u_k \to r)$ with $u_1, \dots, u_k \in A_1$, $u_1 \in N^+(r) \cap A_1$, and $u_k \in N^-(r) \cap A_1$. Since $u_1 \to \dots \to u_k$ alternates between $C_1$ and $C_2$, the cycle length $k + 1$ is odd if and only if $k$ is even, which holds if and only if $u_1$ and $u_k$ lie in opposite parts of $(C_1, C_2)$. By hypothesis, no such directed path $u_1 \to \dots \to u_k$ exists in $D[A_1]$. Hence $D[A_1 \cup \{r\}]$ has no odd directed cycles. By Richardson's Theorem (1953), every induced subdigraph of $D[A_1 \cup \{r\}]$ has an out-kernel, so $D[A_1 \cup \{r\}]$ is OKP. $\square$

---

### Proof of Theorem 2 (Engine 1A: 2-OKP Peeling + $I$-Seeding)

Let $D = A_1 \sqcup A_2 \sqcup I$ be a finite loopless source-free 2-OKP + IS digraph (arbitrary digons and sinks allowed). Set $D' := D - N^+[I]$. Since $I$ is independent, $V(D') \subseteq A_1 \cup A_2$, so $D'$ is 2-OKP.

Iteratively peel sources of $D'$: initialize $R := V(D')$, $K_0 := \emptyset$, $A_0 := \emptyset$. While $S := \mathrm{Src}(D[R]) \neq \emptyset$, set $K_0 \leftarrow K_0 \cup S$, $A_0 \leftarrow A_0 \cup (N^+(S) \cap R)$, and $R \leftarrow R \setminus (S \cup (N^+(S) \cap R))$. Let $H' := D[R]$ at termination.

1. **Structure of $K_0, A_0, H'$:** At each peeling step, $S = \mathrm{Src}(D[R])$ is independent and has no incoming arcs from $R \setminus S$; its out-neighbors in $R$ are removed immediately into $A_0$. Thus $K_0$ is an independent set, $A_0 = N^+_{D'}(K_0)$, there are no arcs in either direction between $K_0$ and $H'$, and $H'$ is source-free 2-OKP.
2. **2-OKP Cover of $H'$:** By Lane 104 Theorem 2, $H'$ admits two disjoint QKs $(P_1, P_2)$ with $|P_1| + |P_2| \le |V(H')|$.
3. **Validity of $Q_i := (I \setminus N^+(K_0 \cup P_i)) \cup K_0 \cup P_i$ ($i \in \{1, 2\}$):**
   - *Independence:* $K_0$ and $P_i$ are independent and non-adjacent in $D$, so $Q_i' := K_0 \cup P_i$ is independent. $I$ is independent, there are no arcs from $I$ to $Q_i'$ (since $Q_i' \subseteq D' = D - N^+[I]$), and no arcs from $Q_i'$ to $I \setminus N^+(Q_i')$ by definition. Hence $Q_i$ is independent.
   - *2-Domination:* Every vertex of $H'$ is 2-dominated by $P_i \subseteq Q_i$. Every vertex of $K_0 \cup A_0$ is 1-dominated by $K_0 \subseteq Q_i$. Every $r \in I$ is either in $Q_i$ (distance 0) or in $N^+(Q_i')$ (distance 1 from $Q_i$). Consequently, every $x \in N^+(I)$ has an in-neighbor $r \in I$ at distance $\le 1$ from $Q_i$, so $x$ is at distance $\le 2$ from $Q_i$. Thus $Q_1, Q_2$ are valid QKs of $D$.
4. **Exact Size Bound:** Letting $e_i := |I \cap N^+(K_0 \cup P_i)|$, we have $|Q_i| = |I| - e_i + |K_0| + |P_i|$. Summing over $i = 1, 2$ and substituting $|P_1| + |P_2| \le |V(H')| = n - |I| - |N^+(I)| - |K_0| - |A_0|$ gives
   $$|Q_1| + |Q_2| \le n + \bigl(|I| - |N^+(I)|\bigr) + \bigl(|K_0| - |A_0|\bigr) - e_1 - e_2.$$
   In particular, whenever $D - N^+[I]$ is source-free ($K_0 = A_0 = \emptyset$) and $|N^+(I)| \ge |I|$, we obtain $|Q_1| + |Q_2| \le n$, hence $\min(|Q_1|, |Q_2|) \le \lfloor n/2 \rfloor$. $\square$

---

### Proof of Theorem 3 (Exact Barriers for 2-Disjoint-QK $N^+$-Cover)

**Theorem 3A (Sharp `2-OKP + IS` Barrier).**
- In the Paley tournament $P_7$ on $\mathbb{Z}_7$ ($i \to i + 1, i + 2, i + 4 \pmod 7$), set $A_1 = \{1, 2, 3\}$, $A_2 = \{4, 5, 6\}$, $I = \{0\}$. Both $P_7[A_1]$ and $P_7[A_2]$ are transitive 3-tournaments (acyclic $\implies$ OKP), $I$ is independent, and $P_7 - \{0\}$ is source-free (every vertex has in-degree $\ge 2$ in $P_7 - \{0\}$). Thus $P_7$ is **Case-1 2-Acyclic + 1v** (hence Case-1 2-OKP + IS). Every QK of $P_7$ is a singleton $\{v\}$ with $|N^+[v]| = 4$, and any two distinct vertices $u, v$ satisfy $|N^+[u] \cup N^+[v]| = 6 < 7$, so $P_7$ has **0** 2-Disjoint-QK $N^+$-Covers.
- Attaching one private sink $s_v$ ($N^-(s_v) = \{v\}$, $d^+(s_v) = 0$) to each $v \in V(P_7)$ yields $P_7^+$ ($n = 14$), which partitions into acyclic $A_1' = \{1, 2, 3, s_1, s_2, s_3\}$, acyclic $A_2' = \{4, 5, 6, s_4, s_5, s_6, s_0\}$, and $I = \{0\}$. Thus $P_7^+$ is **Case-2 2-Acyclic + 1v** (hence Case-2 2-OKP + IS), yet by Lane 112 Theorem B (and Gutin–Koh–Tay–Yeo 2004) $P_7^+$ has **0** pairs of Disjoint QKs. $\square$

**Theorem 3B (Exact Complete $k$-Partite Color-Class $N^+$-Cover Threshold $k \le 6$, Digons Allowed).** Let $D$ be a finite loopless complete $k$-partite digraph ($k \le 6$, digons allowed; i.e., every pair of vertices in distinct parts $C_i, C_j$ has at least one arc between them). Then there exist distinct parts $C_i, C_j$ such that $N^+[C_i] \cup N^+[C_j] = V(D)$.

*Proof.* Suppose for contradiction that for every unordered pair $\{i, j\} \subset [k]$, there exists a vertex $w_{ij} \notin N^+[C_i] \cup N^+[C_j]$. Then $w_{ij} \notin C_i \cup C_j$, so $w_{ij} \in C_{f(\{i, j\})}$ for some $f(\{i, j\}) \in [k] \setminus \{i, j\}$, and there are **no** arcs from $C_i \cup C_j$ to $w_{ij}$. Define an auxiliary digraph $G$ on $[k]$ by placing an arc $a \to b$ iff there exists $c \in [k]$ with $f(\{b, c\}) = a$. We claim $G$ has no digons: if $a \to b$ (via $w_{bc} \in C_a$) and $b \to a$ (via $w_{ad} \in C_b$), then $w_{bc} \in C_a$ has no incoming arc from $C_b$ (so no arc $w_{ad} \to w_{bc}$) and $w_{ad} \in C_b$ has no incoming arc from $C_a$ (so no arc $w_{bc} \to w_{ad}$), contradicting that $D$ is complete $k$-partite. Thus $G$ extends to a tournament $T$ on $k \le 6$ vertices in which every pair $\{i, j\}$ has a common in-neighbor $f(\{i, j\})$, implying $T$ has domination number $\gamma(T) \ge 3$. However, every tournament on $k \le 6$ vertices has $\gamma(T) \le 2$: let $v_1$ have maximum out-degree $d^+(v_1)$; since $\sum d^+ = \binom{k}{2}$, for $k \le 5$ we have $d^+(v_1) \ge k - 2$ (leaving $\le 1$ vertex outside $N^+[v_1]$), and for $k = 6$ we have $d^+(v_1) \ge 3$ (leaving $\le 2$ vertices $u, w$ outside $N^+[v_1]$, which are dominated by whichever of $u, w$ beats the other). Contradiction. Sharp at $k = 7$ via $P_7$. $\square$

---

## 3. Explicit Witnesses & Verification Receipts

All witnesses are verified with exact integer/bitmask arithmetic in `scratch/sqk-lane-5col-joint-and-peel/verify_all.py`:

1. **`W12_iter` ($n = 12$, oriented 5-colorable):**
   - `cols = [0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1]`
   - `arcs = [(0,1),(0,7),(0,8),(0,9),(1,3),(1,4),(1,10),(2,0),(2,4),(2,9),(3,0),(3,2),(3,11),(4,0),(4,3),(5,4),(6,3),(6,7),(7,1),(7,3),(7,5),(8,1),(8,7),(8,9),(9,1),(9,3),(9,6),(9,7),(10,7),(11,2),(11,7)]`
   - Fails 15/15 choices under 1-step Lane 112 Theorem A; closed on 4/15 choices by Theorem 1.2 (Iterated Shift + Absorption).
2. **`H5(5)` ($n = 25$, sink-free oriented strongly connected All-Case-2 5-colorable):**
   - Color class $C_c = \{h_c\} \cup L_c$ ($|L_c| = 4$) for $c \in \mathbb{Z}_5$, with arcs $h_c \to h_{c+1}$, $h_c \to L_{c+2}$, and $L_c \to h_{c+1}$.
   - Engine 1A yields $|Q_1| = |Q_2| = 13 > 12 = \lfloor 25/2 \rfloor$ on all 5 color classes (generalizing to $3m - 2 > \lfloor 5m/2 \rfloor$ for $m \ge 5$).
3. **`W7_minqk` ($n = 7$, oriented 5-colorable):**
   - `cols = [0, 1, 2, 3, 4, 2, 4]`, `arcs = [(0,3),(0,4),(0,6),(1,0),(1,2),(2,4),(3,1),(3,5),(4,1),(4,5),(5,1),(6,3)]`
   - $Q_1 = \{2, 5, 6\}$ is an inclusion-minimal QK with **0** disjoint QKs in $D - Q_1$ (while $D$ admits 4 valid 2-disjoint-QK $N^+$-covers).
4. **`W6_q1` ($n = 6$, oriented 5-colorable):**
   - `cols = [0, 1, 2, 3, 4, 2]`, `arcs = [(0,2),(0,4),(1,0),(2,3),(3,0),(3,1),(4,3),(4,5),(5,0)]`
   - Lane 109's $Q_1^* = \{1, 2, 5\}$ has **0** disjoint QKs in $D - Q_1^*$, whereas $\{1, 4\}, \{2, 5\}$ is a valid 2-disjoint-QK $N^+$-cover.

### Source Files in `scratch/sqk-lane-5col-joint-and-peel/`
- `verify_all.py` — Exact Python verification of all 4 suites (exit code 0).
- `probe_chromatic_and_d8.cpp`, `probe_p7_6col_and_d8.cpp` — 5/6/7-colorable SA & `W6_q1` extraction.
- `probe_engines_5col.cpp`, `probe_irred_and_alg.cpp`, `probe_hard_5col_structure.cpp` — Engine 1A, Clow 5.1, minimal-QK, and Theorem-A-irreducible probes.
- `probe_m1_and_kpartite.cpp`, `probe_structured_5col_and_h5.cpp` — Complete 5/6-partite SA, $KG(7,2)$, $C_5 \boxtimes C_5$, Mycielski(Grötzsch), and $H_5(m)$ verification.
- `probe_alg_j1.cpp`, `sa_j1_and_iter_abs.cpp`, `extract_witnesses_and_sa_iter.cpp` — Algorithm J1 & Iterated Shift + Absorption SA and witness extraction.
