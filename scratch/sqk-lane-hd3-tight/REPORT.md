# Direct Integral SQK Hall Engines: `Hd3`, Minimum-QK Obstructions, and Tight-Digraph Hall

Working directory: `scratch/sqk-lane-hd3-tight/`
Exact verifier: `scratch/sqk-lane-hd3-tight/verify_all.py` (all 5 exact verification suites pass).

## Executive Summary

We attacked the two 100%-surviving Direct Integral SQK Hall candidates from Lane 52 (`sc_1900e6ae00c2dd0758b51850a4c626cec1872e0e7769fbce3139be40dfc2f3f3`):
1. **Undirected Distance-$\le 3$ Hall (`Hd3`)** and its directed sub-engine **`b1f2`** ($N^-(a) \cup N^+(a) \cup N^+(N^-(a)) \cup N^{+2}(N^-(a))$).
2. **Tight-Digraph Hall (`H2_allmin` and `H1_any`)** on digraphs with $\gamma_{QK}(D) = \lfloor n/2 \rfloor$.

### Key Results

1. **Unconditional Theorem 1 (Independent-Set 1-Domination Lemma — 4-line proof):**
   Every finite loopless digraph $H$ (allowing sources and digons) and every independent set $S \subseteq V(H)$ admits a quasi-kernel $Q \in \mathcal{Q}(H)$ that 1-dominates $S$ ($S \subseteq Q \cup N^+_H(Q)$).
   - *Impact on `Hd3`:* Explains why every single-layer independent-set leaf-attachment gadget fails to refute `Hd3_any` (even `C3_depth2_back(k2=5)`, where 130/131 QKs fail `Hd3`, retains the 1 independent-set kernel `{b_0, b_1, b_2}`).

2. **Exact Refutation of `Hd3_anymin`, `Hd3_allmin`, `b1f2_anymin`, and `b1f2_allmin` (even on strongly connected oriented digraphs):**
   - `Petal_Hd3(m=4, r=5)` ($n = 24$, oriented, source-free, connected): has a **unique** minimum quasi-kernel $Q^*$ of size $6$ (out of $1{,}633$ QKs), which violates `Hd3` with deficiency $1$ and `b1f2` with deficiency $2$ (while `Hd4` and `Hd3_any` hold with deficiency $0$). For general $(m, r=m+1)$, `Hd3` deficiency on the unique min-QK is $m - 3 \to \infty$.
   - `SC_Petal_Hd3(m=7, r=8)` ($n = 38$, **strongly connected**, oriented, source-free, sink-free): has a **unique** minimum quasi-kernel $Q^*$ of size $9$ (out of $181{,}762$ QKs), which violates `Hd3` with deficiency $1$ and `b1f2` with deficiency $4$ (while `Hd4` and `Hd3_any` hold). For general $(m, r=m+1)$, `Hd3` deficiency is $m - 6 \to \infty$.
   - **Sharp Selection Dichotomy for `Hd3_any`:** On `C3_depth2_back(k2=5)` ($n = 21$), **only** the unique minimum QK satisfies `Hd3` ($1/131$ QKs), whereas on `Petal_Hd3(4,5)` ($n = 24$) and `SC_Petal_Hd3(7,8)` ($n = 38$), **no** minimum QK satisfies `Hd3` and only non-minimal QKs pass. Thus any proof of `Hd3_any` cannot select $Q$ solely by minimizing or maximizing $|Q|$.

3. **`Hd3_any` (Existential Distance-$\le 3$ Hall) Survives All Attacks:**
   Zero failures across all random searches, direct SA ($n=8..18$), SA seeded from `C3_depth2_back` ($n=18, 21, 24$, stuck at `ok=1`), `U(Q)`-core and subset-$S$ leaf-attachment searches (140,000+ digraphs $n=4..9$), and the full structured gadget zoo (up to $n=38$).

4. **Target 2 — Tight-Digraph `H2_allmin` & `H1_any` Survive All Attacks + Exact Twin-Leaf Obstruction Theorem:**
   - Zero failures of `H2_allmin` and `H1_any` across all tight digraphs tested ($n=6..14$), forced $|A|=2, |N_D(A)|=1$ ($n=6..14$), and forced $|A|=3, |N_D(A)| \le 2$ ($n=7..13$).
   - **Unconditional Reduction (Twin-Leaf Tightness Obstruction):** If a tight digraph $D$ of order $n$ ($\gamma_{QK}(D) = \lfloor n/2 \rfloor$) has a minimum QK $Q^*$ containing $A = \{a_1, a_2\}$ with $N_D(A) = \{v\}$, then $v$ must have an out-neighbor in $Q^* \setminus A$ (so $d^+_{D-A}(v) \ge 1$) and removing $\{v\} \cup N^+_{D-A}(v)$ from $D - A$ leaves a subgraph $H$ of order $\le n - 4$. Whenever $H$ is source-free (and SQK holds at order $\le n - 4$), Theorem 1 produces a QK of $D$ of size $\le \lfloor n/2 \rfloor - 1$, contradiction. Thus any twin-leaf violation in a tight digraph or minimum SQK counterexample must force sources in $H$, and more generally must violate Vertex 1-Domination SQK on $D - A$ (which itself had 0 failures across SA on $m=3..11$).

## Exact Proofs

### Theorem 1 (Independent-Set 1-Domination Lemma)
**Statement.** Let $H$ be any finite loopless digraph and $S \subseteq V(H)$ an independent set. Then $H$ admits a quasi-kernel $Q \in \mathcal{Q}(H)$ such that $S \subseteq Q \cup N^+_H(Q)$.

**Proof.** Let $H' = H - (S \cup N^+_H(S))$. By Chvátal–Lovász, $H'$ admits a quasi-kernel $Q' \in \mathcal{Q}(H')$. Define
$$Q = Q' \cup (S \setminus N^+_H(Q')).$$
1. *Independence:* $Q'$ and $S$ are independent. There are no arcs from $S$ to $Q'$ because $Q' \cap N^+_H(S) = \emptyset$, and no arcs from $Q'$ to $S \setminus N^+_H(Q')$ by definition.
2. *1-domination of $S$:* Every $s \in S$ lies in $Q$ or in $N^+_H(Q') \subseteq N^+_H(Q)$.
3. *2-domination of $V(H)$:* Every $v \in V(H')$ is 2-dominated by $Q' \subseteq Q$; every $s \in S$ is 1-dominated by $Q$; every $u \in N^+_H(S)$ has an in-neighbor $s \in S$, which is either in $Q$ (so $u \in N^+_H(Q)$) or in $N^+_H(Q')$ (so $u \in N^{+2}_H(Q') \subseteq N^{+2}_H(Q)$). $\square$

### Theorem 2 (Refutation of `Hd3_anymin` and `b1f2_anymin`)
**Construction (`Petal_Hd3(m, r)` with $r = m + 1$, $m \ge 4$):**
- Core 1 ($\vec{C}_3$): $0 \to 1 \to 2 \to 0$ (roles: $v=0, q_1=1, x=2$).
- Bridge: $1 \to 3 \to 4$ (roles: $w=3, q_0=4$).
- Petals on $q_0 = 4$: $r$ vertex-disjoint $\vec{C}_3$'s $4 \to y_i \to z_i \to 4$ ($i=1,\dots,r$).
- Leaves: $L_0$ of size $m$ ($0 \to L_0$) and $U$ of size $m+1$ ($3 \to U$).

Total order: $n = 5 + 2r + 2m + 1$.
- $Q^* = \{1, 4\} \cup L_0$ is a QK of size $2 + m$.
- Any QK avoiding $1$ must either pick $\{0, 4\} \cup U$ (size $2 + m + 1$) or pick $3$ (blocking $4$, leaving every $z_i$ at distance $3$ from $3$ and forcing $\ge r = m + 1$ petal vertices, total size $\ge 2 + r = 3 + m$).
- Hence $Q^*$ is the **unique** minimum QK, and $N^{\le 3}_{\mathrm{undir}}(L_0) \setminus Q^* = \{0, 2, 3\}$ has size $3 < m = |L_0|$ (deficiency $m - 3$).

**Strongly Connected Oriented Variant (`SC_Petal_Hd3(m, r)` with $r = m + 1$, $m \ge 7$):**
Add two vertices $a_1 = 5, b_1 = 6$ with arcs $1 \to 5 \to 6 \to 2$, $L_0 \to 5$, $U \to z_0$, and $z_0 \to 6$. Then $D$ is strongly connected, oriented, source-free, sink-free, of order $n = 7 + 2r + 2m + 1$ ($n = 38$ at $m=7, r=8$), has unique min-QK $Q^* = \{1, 4\} \cup L_0$ of size $m + 2 = 9$, and $|N^{\le 3}_{\mathrm{undir}}(L_0) \setminus Q^*| = |\{0, 2, 3, 5, 6, z_0\}| = 6 < m$ (deficiency $m - 6 = 1$).

### Theorem 3 (Twin-Leaf Tightness Obstruction)
Let $D$ be a finite loopless source-free digraph of order $n$ with $\gamma_{QK}(D) \ge \lfloor n/2 \rfloor$, and let $Q^*$ be a minimum QK of $D$ containing $A = \{a_1, a_2\}$ with $N_D(A) = \{v\}$.
1. If $q \to v$ for some $q \in Q^* \setminus A$, then $q$ 1-dominates $v$ and 2-dominates $N^+_D(v) \supseteq A$, so $Q^* \setminus A$ is already a QK of $D$ of size $|Q^*| - 2$, contradicting minimality.
2. If $v$ is not adjacent to $Q^* \setminus A$, then $(Q^* \setminus A) \cup \{v\}$ is a QK of $D$ of size $|Q^*| - 1$, contradicting minimality.
3. Hence $v \to q$ for some $q \in Q^* \setminus A$, so $d^+_{D-A}(v) \ge 1$ and $H = (D - A) - (\{v\} \cup N^+_{D-A}(v))$ has order $\le n - 4$.
4. If $H$ is source-free and satisfies SQK ($\gamma_{QK}(H) \le \lfloor |V(H)|/2 \rfloor \le \lfloor n/2 \rfloor - 2$), then taking a min-QK $Q'$ of $H$ and applying Theorem 1 yields $Q_1 = Q' \cup (\{v\} \setminus N^+_{D-A}(Q')) \in \mathcal{Q}(D - A)$ that 1-dominates $v$, hence 2-dominates $A$, giving $Q_1 \in \mathcal{Q}(D)$ of size $\le |Q'| + 1 \le \lfloor n/2 \rfloor - 1 < \gamma_{QK}(D)$, contradiction. $\square$

## Scripts & Artifacts
- `verify_all.py`: Independent exact verifier for all 5 theorems/counterexamples.
- `attack_hd3_core.cpp`, `attack_suite.cpp`, `test_v1dom_and_hd3.cpp`, `zoo_and_tight_inspect.cpp`, `sa_from_1ok.cpp`, `test_hd3_allmin_and_b1f2.cpp`, `attack_forced_hd3_allmin.cpp`: Target 1 (`Hd3`, `Hd3_allmin`, `b1f2`) search and SA scripts.
- `attack_tight_and_hd3.cpp`, `attack_tight_forced_H2.cpp`, `deep_attack_both.cpp`, `inspect_tight_h2.cpp`: Target 2 (`Tight H2_allmin` / `H1_any` / `H1_allmin`) search and inspection scripts.
- `test_hd3_allmin.py`, `test_sc_petal_hd3.py`: Standalone construction verifiers for `Petal_Hd3` and `SC_Petal_Hd3`.
