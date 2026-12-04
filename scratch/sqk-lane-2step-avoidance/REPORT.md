# 2-Step / King-Domination In-Cover Avoidance: Breaking the $n_0 = 7$ Barrier, Back-Arc Lifting, and 5-Colorable Pair-Split

## Executive Summary

Building on Lane 35's **Fractional Max-Weight-IS Split (Lemma A\*, Theorem 4)** and **Out-Kernel-Perfect In-Cover Avoidance (Lemma B)**, we establish:

1. **Exact 7-Vertex Fractional KP Classification (Theorem 1 — Unconditional, including digons):**
   For every finite loopless 7-vertex digraph $D$,
   $$\chi_{\mathrm{KP}, f}(D) \le 2 \iff D \not\cong \mathrm{Paley}_7.$$
   Combined with Lane 35's Theorem 3, this **breaks the $n_0 = 7$ non-2-KP barrier** across all 7,280 non-$\mathrm{Paley}_7$ non-2-KP 7-tournaments (3 isomorphism classes, all with exact $\chi_{\mathrm{KP}, f} = 2$) AND all non-tournament 7-vertex digraphs (including non-edges and digons), reducing the entire $\alpha(D) \le 7$ Full FSQK problem to the **sole** core $D[U] \cong \mathrm{Paley}_7$.
2. **$\mathrm{Paley}_7 + Q$ with Arbitrary Back-Arcs ($R = \emptyset$) Solved Unconditionally (Theorem 2):**
   Using our new **Out-Star / King Reverse-Lifting Lemma (Lemma K)**, on any source-free digraph $D$ with $V(D) = U \sqcup Q$, $D[U] \cong \mathrm{Paley}_7$, bijection $u_i \to q_i$, and arbitrary back-arcs $Q \to U$, at least $\lceil 7/4 \rceil = 2$ kings succeed, and ANY 2 succeeding kings plus 2 Lemma B transitive triples yield an exact 4-QK uniform distribution with $\Pr[q \in F] = 1/2$ for all $q \in Q$.
3. **External $R \ne \emptyset$ Obstruction & Remaining Subcase for $\alpha(D) \le 7$:**
   We exhibit a 21-vertex $\alpha(D) = 7$ source-free digraph where **both** Lemma K and 2-Step Single-Vertex Reverse-Lifting (Lemma K2) fail on all 7 kings simultaneously ($R_i = Z_i$ is an independent set hitting only $u_i$), yet exact king avoidance $F_i = \{u_i\} \cup (Q \setminus E_i) \in \mathcal{Q}(D)$ still holds for all 7 kings via external 2-step paths through $R \setminus Z_i$. Under SA on $|R| = 0..7$, `min_kings_avoidable` never dropped below $4/7$ (while only $2/7$ is required).
4. **Refutation of Naive Back-Arc Lifting (Target 2a — Theorem 3):**
   We construct an explicit **9-vertex oriented source-free counterexample $D_9$** with independent set $Q$ ($|Q| = 4$) and $S = \{u_0\} \in \mathcal{Q}(D_9 - Q)$ such that **zero** quasi-kernels $F \in \mathcal{Q}(D_9)$ avoid $E(S) = Q \cap N^{++}_{D_9}[S] = \{q_1, q_2, q_3\}$ (while Theorem 4 and even Pair-Split still hold on $Q$ via modified 2-subsets).
5. **5-Colorable Pair-Split Survives $(K_{2,2,2,2,1}^*)^+$ and Extensive SA (Target 3):**
   We construct an explicit 9-vertex source-free 5-colorable orientation $K_{2,2,2,2,1}^*$ with $0/126$ out-KP 5-subsets ($\alpha_{\mathrm{KP}} = 4$, $\chi_{\mathrm{KP}, f} \ge 9/4 > 2$), yet $(K_{2,2,2,2,1}^*)^+$ satisfies Pair-Split with **20 pairs** (e.g. $S_1 = \{6, 7\}, S_2 = \{8\}$). Across 15,000+ random complete 5-partite orientations, SA on complete and general sparse/dense 5-colorable $H^+$ ($n = 8..12$, oriented and with digons), general 5-colorable $D$ ($n = 10, 12$), and 199 random orientations of 5-chromatic $KG(7, 2)^+$ (21 vertices), **0 Pair-Split failures** occurred. Uniform over all QKs of $H$ simultaneously achieves $\Pr[q \in F] \le 6/13 < 1/2$ on $(K_{2,2,2,2,1}^*)^+$ and $3/7 < 1/2$ on $\mathrm{Paley}_7^+$.

---

## 1. Target 1: Breaking the $n_0 = 7$ Barrier for $\alpha(D) \le 7$

### Lemma 1 (4-Vertex Out-KP Monotonicity, Including Digons)
Let $D$ be any finite loopless digraph (possibly with digons), and let $T$ be any tournament completion of $D$ (obtained by orienting each non-edge arbitrarily and retaining one arc from each digon). Then **every out-KP subset of $T$ of size $\le 4$ is also out-KP in $D$**.

*Proof.* Every digraph on $\le 2$ vertices is out-KP. A 3-vertex digraph is out-KP iff it is not an induced $\vec{C}_3$; replacing non-edges or digons by single arcs never destroys an induced $\vec{C}_3$. On 4 vertices (verified exhaustively across all $2^{12} = 4{,}096$ 4-vertex digraphs and $1{,}680$ completions of all non-out-KP ones in `verify_all.py`), every non-out-KP 4-vertex digraph either contains an induced $\vec{C}_3$ (preserved in $T$) or is one of the 6 labeled copies of the semicomplete 4-cycle with 2 diagonal digons (whose outer directed 4-cycle of single arcs is preserved in $T$, so $T$ is non-transitive and hence non-out-KP). $\square$

### Theorem 1 (Exact 7-Vertex Fractional KP Classification)
For every 7-vertex loopless digraph $D$ (oriented or with digons),
$$\chi_{\mathrm{KP}, f}(D) \le 2 \iff D \not\cong \mathrm{Paley}_7.$$

*Proof.*
- ($\Rightarrow$) $\mathrm{Paley}_7$ is a tournament with $0$ transitive 4-subsets, so every out-KP subset has size $\le 3$ and $\chi_{\mathrm{KP}, f}(\mathrm{Paley}_7) = 7/3 > 2$.
- ($\Leftarrow$, Tournament case) Exhaustive enumeration of all $2^{21} = 2{,}097{,}152$ labeled 7-vertex tournaments (`check_7v_classes.cpp`) shows that the $7{,}520$ non-2-out-KP tournaments partition into exactly **4 isomorphism classes**:
  - **Class `5617`** (560 labeled, scores $(2,2,2,3,4,4,4)$): exact $\chi_{\mathrm{KP}, f} = 2$ via weight $1/2$ each on $\{0,3,4\}, \{0,5,6\}, \{1,2,3,6\}, \{1,2,4,5\}$.
  - **Class `9522`** (5,040 labeled, scores $(2,3,3,3,3,3,4)$): exact $\chi_{\mathrm{KP}, f} = 2$ via weight $1/2$ each on $\{1,3,5\}, \{1,4,6\}, \{0,2,3,4\}, \{0,2,5,6\}$.
  - **Class `22066`** (1,680 labeled, scores $(3,3,3,3,3,3,3)$): exact $\chi_{\mathrm{KP}, f} = 2$ via weight $1/2$ each on $\{2,3,5\}, \{2,4,6\}, \{0,1,3,4\}, \{0,1,5,6\}$.
  - **Class `85298`** (240 labeled, $\mathrm{Paley}_7$): exact $\chi_{\mathrm{KP}, f} = 7/3$.
  All 4 primal=dual certificates are verified with exact `Fraction` arithmetic in `verify_all.py`.
- ($\Leftarrow$, Non-tournament case) If $D$ is not a tournament, it has at least one non-edge or digon $\{a, b\}$. Choose any tournament completion $T_1$ of $D$. If $T_1 \cong \mathrm{Paley}_7$ (which is 3-regular), reversing the single arc on $\{a, b\}$ produces another valid tournament completion $T_2$ of $D$ with score sequence $(2,3,3,3,3,3,4)$, so $T_2 \not\cong \mathrm{Paley}_7$. Hence $D$ admits a tournament completion $T \not\cong \mathrm{Paley}_7$ with $\chi_{\mathrm{KP}, f}(T) \le 2$ using only out-KP subsets of size $\le 4$. By Lemma 1, every such subset is out-KP in $D$, so $\chi_{\mathrm{KP}, f}(D) \le \chi_{\mathrm{KP}, f}(T) \le 2$. $\square$

### Corollary 1 (Reduction of $\alpha(D) \le 7$ to Pure $\mathrm{Paley}_7$ Cores)
By Lane 35's Theorem 3 (Lemma A\* + Lemma B), every source-free digraph $D$ with $\alpha(D) \le 7$ in which every 7-element independent set $Q$ admits a minimal in-cover $U \subseteq V(D) \setminus Q$ with either $|U| \le 6$ or $D[U] \not\cong \mathrm{Paley}_7$ satisfies $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ (and Full SQK).

### Lemma K (Universal Out-Star Reverse-Lifting) & Lemma K2 (2-Step Single-Vertex Reverse-Lifting)
Let $D$ be any finite loopless digraph and $u \in V(D)$:
- **Lemma K:** Let $W \subseteq N^+_D[u]$ contain $u$, let $R_W := V(D) \setminus N^+_D[W]$, and let $Q' \in \mathcal{Q}(D[R_W])$. If $W' := W \setminus N^+_D(Q')$ has an out-1-kernel $K$ (which holds whenever $u \notin N^+_D(Q')$, or $|W'| \le 2$, or $D[W \setminus \{u\}]$ is out-KP), then $F := Q' \cup K \in \mathcal{Q}(D)$ satisfies $F \cap N^+_D(W) = \emptyset$.
- **Lemma K2:** Let $Z_u := V(D) \setminus N^{++}_D[\{u\}]$. If there exists $Q' \in \mathcal{Q}(D[Z_u])$ with $u \notin N^+_D(Q')$, then $F := Q' \cup \{u\} \in \mathcal{Q}(D)$ satisfies $F \cap (N^{++}_D[\{u\}] \setminus \{u\}) = \emptyset$.

### Theorem 2 ($\mathrm{Paley}_7 + Q$ with Arbitrary Back-Arcs, $R = \emptyset$)
Let $D$ be a source-free digraph with $V(D) = U \sqcup Q$, $Q = \{q_0, \dots, q_6\} \in \mathcal{I}(D)$, $D[U] \cong \mathrm{Paley}_7$, arcs $U \to Q$ forming the bijection $u_i \to q_i$, and **arbitrary** back-arcs $Q \to U$. Then there exists a 4-QK uniform distribution $\mu \in \Delta(\mathcal{Q}(D))$ with $\Pr_{F \sim \mu}[q \in F] = 1/2$ for all $q \in Q$.

*Proof.* For each $i \in \mathbb{Z}_7$, let $W_i = N^+_U[u_i]$ (size 4) and $E_i = \{q_k : u_k \in W_i\}$. Because $u_i$ is a king of $\mathrm{Paley}_7$, $R_{W_i} = Q \setminus E_i$, an independent set of size 3, so $Q' = Q \setminus E_i$ is its unique QK. By Lemma K, king $i$ fails iff $N^+_D(Q \setminus E_i) \cap W_i = \{u_i\}$, i.e., there exists $w \in N^-_U(i)$ with $q_w \to u_i$ and no arc from $Q \setminus E_i$ to $N^+_U(u_i)$. In $\mathrm{Paley}_7$, every arc $w \to i$ lies in a unique transitive triple $w \to j \to i$; for this $j$, we have $q_w \in Q \setminus E_j$ and $u_i \in N^+_U(u_j)$, so $q_w \to u_i$ hits $W_j \setminus \{u_j\}$ and forces king $j$ to **succeed**! Each succeeding king $j$ can absorb at most $|N^+_U(j)| = 3$ failing kings, so $|F_{\text{fail}}| \le 3 |S_{\text{ok}}| \implies |S_{\text{ok}}| \ge \lceil 7/4 \rceil = 2$. Finally, $\mathrm{Paley}_7$ is arc-transitive (verified explicitly for all $\binom{7}{2} = 21$ pairs in `verify_all.py`): any 2 succeeding kings (e.g. $E_0 = \{0,1,2,4\}$ and $E_1 = \{1,2,3,5\}$) together with 2 Lemma B transitive triples ($T_1 = \{6,0,3\}$ and $T_2 = \{6,4,5\}$) cover every $q_k \in Q$ with exact multiplicity $2/4 = 1/2$. $\square$

### External $R \ne \emptyset$ Subcase & Scaling to $\alpha(D) \le 8$
- When $R = V(D) \setminus (Q \cup U) \ne \emptyset$, the 21-vertex $\alpha(D) = 7$ source-free digraph in `verify_all.py` (Check 5: $U = \mathrm{Paley}_7$, $R = \mathrm{Paley}_7$, $u_i \to q_i$, $r_i \to u_i$, $q_{i+1}, q_{i+2}, q_{i+4} \to r_i$, $u_i \to r_j$ for $u_i \to u_j$) causes **both** Lemma K and Lemma K2 to fail on all 7 kings ($R_i = Z_i = \{q_{i+3}, q_{i+5}, q_{i+6}, r_i\}$ is independent). Yet $F_i = \{u_i\} \cup (Q \setminus E_i) \in \mathcal{Q}(D)$ still avoids $E_i$ for all 7 kings via the external 2-step path $q_{i+6} \to r_{i+5} \to r_i$ through $R \setminus Z_i$.
- Targeted SA (`sa_paley7_exact_avoid.cpp`) on $|R| \in \{0,1,2,3,4,6,7\}$ (both with and without $\alpha(D) \le 7$) never reduced the number of kings admitting an exact QK avoiding $E_i$ below $4/7$ (only $2/7$ is needed). Closing this sole external-$R$ subcase would complete an unconditional proof of $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ for all $\alpha(D) \le 7$.
- At $n = 8$, random 8-vertex tournaments are 2-out-KP $95.46\%$ of the time ($4{,}773/5{,}000$).

---

## 2. Target 2: Refutation of Naive Back-Arc Lifting (WLQK $\implies$ FSQK)

### Theorem 3 (9-Vertex Oriented Source-Free Counterexample $D_9$)
Let $V(D_9) = U \sqcup Q$ with $U = \{4, 5, 6, 7, 8\}$ and $Q = \{0, 1, 2, 3\}$, and arcs:
- $4 \to \{5, 6, 7\}$, $\vec{C}_3$: $5 \to 6 \to 7 \to 5$, $\{5, 6, 7\} \to 8 \to 4$ (a 5-vertex tournament with king $4$);
- $5 \to 0,\; 6 \to 1,\; 7 \to 2,\; 8 \to 3$;
- one single back-arc $3 \to 4$.

Then $D_9$ is oriented and source-free, $Q \in \mathcal{I}(D_9)$, $S = \{4\} \in \mathcal{Q}(D_9 - Q)$, and $E(S) = Q \cap N^{++}_{D_9}[S] = \{0, 1, 2\}$. Yet **none** of the 13 quasi-kernels of $D_9$ is disjoint from $E(S)$:
- Any $F \in \mathcal{Q}(D_9)$ avoiding $\{0, 1, 2\}$ must 1-dominate $\{5, 6, 7\} = \vec{C}_3$; since $U$ is a tournament and $3$ has no arcs to $\{5, 6, 7\}$, this forces $4 \in F$.
- Since $3 \to 4$ and $8 \to 4$, neither $3$ nor $8$ can join $F$, so $F = \{4\}$, which fails to 2-dominate $3$ (at distance 3).

On $n \in \{6, 7, 8\}$, 60,000 random trials found 0 failures (suggesting $n = 9$ is minimal). On $D_9$, Theorem 4 (and Pair-Split) still hold easily on $Q$ via modified 2-subsets $\{0,1\}, \{1,2\}, \{2,0\}$ (Lemma B on transitive triples $\{4,5,6\}$, etc.) plus $\{3\}$.

---

## 3. Target 3: 5-Colorable & $\vec{\chi} \le 3$ Source-Free Digraphs via Theorem 4

- **Explicit $K_{2,2,2,2,1}^*$ ($\alpha_{\mathrm{KP}} = 4$, $\chi_{\mathrm{KP}, f} \ge 9/4 > 2$):**
  On parts $\{0,1\}, \{2,3\}, \{4,5\}, \{6,7\}, \{8\}$, the 32-arc source-free orientation in `verify_all.py` (Check 6) has **0/126** out-KP 5-subsets (so 1-step KP avoidance caps at $4/9 < 1/2$).
- **Pair-Split Holds on $(K_{2,2,2,2,1}^*)^+$:**
  It has 13 QKs and **20 Pair-Split pairs**, e.g. $S_1 = \{6, 7\}$ and $S_2 = \{8\}$ satisfy $N^+[S_1] \cup N^+[S_2] = V$.
- **0 Pair-Split Failures Across All 5-Colorable Benchmarks:**
  - 15,000 random orientations of $K_{2,2,2,2,1}^+$ and $K_{2,2,2,2,2}^+$: 0 fails.
  - SA on complete 5-partite $H^+$ ($n = 9, 10, 11, 12$): 0 fails.
  - SA on general sparse/dense 5-colorable $H^+$ ($n = 8..12$, both oriented and with digons): 0 fails.
  - General 5-colorable $D$ ($n = 10, 12$, color classes): 0 fails.
  - 199 random orientations of 5-chromatic $KG(7, 2)^+$ (21 vertices): 0 fails.
  - Note: an attempted $H_0 \cup C_5$ sink-gadget does not refute 5-colorable Pair-Split because distance-2 sinks in $C_5$ remain non-adjacent to $S$ and can still be added to $F$.
- **Simultaneous Avoidance on $(K_{2,2,2,2,1}^*)^+$ and $\mathrm{Paley}_7^+$:**
  The uniform distribution over all QKs of $H$ achieves exact $\Pr[q \in F] \le 6/13 < 1/2$ on $(K_{2,2,2,2,1}^*)^+$ and $3/7 < 1/2$ on $\mathrm{Paley}_7^+$.

---

## Verification Artifacts
- `scratch/sqk-lane-2step-avoidance/verify_all.py`: 6/6 exact-`Fraction` & exhaustive checks pass.
- `scratch/sqk-lane-2step-avoidance/check_7v_classes.cpp`: exhaustive $2^{21}$ 7-tournament classification into 4 non-2-KP isomorphism classes.
- `scratch/sqk-lane-2step-avoidance/probe_2step.cpp`, `probe_targets.cpp`, `probe_deep.cpp`, `probe_alpha7_and_5col.cpp`, `sa_paley7_R.cpp`, `sa_paley7_exact_avoid.cpp`, `probe_wave2.cpp`: C++17 exhaustive/SA suites.
