# Vertex-Specific / Cyclic-Preference Scarf's Lemma on $\mathcal{Q}(D)$ (`S2b-FSQK`)

## Executive Summary

We investigated **vertex-specific / cyclic-preference Scarf's Lemma** on the vertex–quasi-kernel incidence matrix $A_{v, Q} = \mathbf{1}[v \in Q]$ ($b = \mathbf{1}$) as a topological route to Full FSQK ($\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$, which implies $\exists Q \in \mathcal{Q}(D),\, 2|Q| \le |V|$). Every theorem and counterexample below is certified in exact `Fraction` arithmetic by `scratch/sqk-lane-scarf-cyclic/verify_all.py`.

### Headline Findings

1. **Exact Existential Scarf Characterization (Proved, Theorem 1):** For **every** finite digraph $D$,
   $$\mathrm{val}_{\mathrm{FSQK}}(D) \le \frac{1}{2} \iff \exists \{\prec_v\}_{v \in V} \text{ admitting a Scarf dominating BFS } x \text{ with } \sum_{Q \in \mathcal{Q}(D)} x_Q \ge 2.$$
   Constructed explicitly in 8 lines via any optimal BFS $x^*$ of $\max \sum x_Q$ s.t. $Ax \le \mathbf{1}$, linear independence of $A_{T, S}$, and Hall's Marriage Theorem $\phi : S \hookrightarrow T$. Verified constructively on `Paley_11^+` (recovering exact $\sum x_Q = 11/5$, $\max P = 5/11$).
2. **Strong Scarf Universality on 2-Disjoint-QK Digraphs & Exact Uniqueness on `GKTY-14` (Proved, Theorem 2):**
   - Whenever $D$ has two disjoint QKs $Q_1, Q_2$, ranking $Q_i$ strictly first on all $v \in Q_i$ forces **every** dominating feasible solution $x$ to satisfy $x_{Q_1} = x_{Q_2} = 1$, hence $\sum x_Q \ge 2$.
   - On the 0-disjoint-pair benchmark `GKTY-14` ($\mathrm{Paley}_7^+$, $n=14$, 56 QKs, 7 minimal QKs), exact exhaustion over all 71 minimal-QK BFSs proves that under the **Cyclic Fano Order**, $x = (1/3)^7$ ($\sum x_Q = 7/3$, $\max P = 3/7 < 1/2$) is the **unique** minimal-QK dominating BFS.
3. **Automorphism-Symmetry Obstruction & Refutation of Canonical Preference Orders (P1–P4) (Proved + Exact Witnesses, Theorem 3):**
   - On `GKTY-14` ($\mathrm{Paley}_7^+$), $\mathrm{Stab}_{\mathrm{Aut}(\mathrm{Paley}_7^+)}(q_v) \cong \mathbb{Z}_3$ acts transitively on the 3 minimal QKs containing $q_v$. Hence **no** isomorphism-invariant vertex-specific score (including P1, P2b, P3, P4c) can distinguish them; all reduce purely to their tie-breaker.
   - Pure cyclic / out-distance orders without `small|Q|` first (`P2a`, `P2b`) already fail at **$n = 8$** (oriented source-free, 6 QKs, exact $\sum x_Q = 1, \max P = 1$).
   - `P4a_smallQ_cyclic_asc` (and `P1a/b`, `P3a/b`, `P4c`) beat canonical `GKTY-14` and `Paley_11^+` ($\sum x_Q = 2, \max P = 1/2$) and had **0 failures** across random + SA attacks on general source-free digraphs ($n = 6..10$, oriented and with digons). However, `P4b_smallQ_cyclic_desc` fails on canonical `Paley_11^+` (exact $\sum x_Q = 7/4$, $\max P = 4/7$, despite `dom1 = 0`), and `P4a_smallQ_cyclic_asc` fails on **33/200 random vertex relabelings of `GKTY-14`** (exact $\sum x_Q = 1, \max P = 1$) and **2/98 random 9-vertex $T^+$**.
4. **Coordinated Cyclic $T^+$ Order Eliminates Single-QK Collapse (`dom1 = 0` for all $5040$ permutations on `Paley_7^+`), Yet Fails via Small Fractional Blocking Sets ($5/3$ and $3/2$):**
   - Assigning each sink $q_u$ of $T^+$ the cyclic position $\sigma(u)$ of its in-neighbor $u$ provably forces `dom1 = 0` across **all $7! = 5040$ permutations $\sigma$** on `Paley_7^+` (because $T[N^-(k)] \cong C_3$ has no sink).
   - **Key structural discovery:** Eliminating single-QK dominating solutions (`dom1 = 0`) is **insufficient** to guarantee $\sum x_Q \ge 2$! Even with `dom1 = 0`, 15/500 random $\sigma$ on `Paley_7^+` produce an **exact 4-QK dominating BFS of weight $5/3 < 2$** ($\max P = 3/5$; witness `sigma = [3, 1, 6, 4, 0, 2, 5]`), and 52/100 random $\sigma$ on `Paley_11^+` produce an **exact 3-QK triangle dominating BFS of weight $3/2 < 2$** ($\max P = 2/3$; witness `sigma = [0, 4, 3, 7, 10, 1, 2, 5, 8, 9, 6]`).
   - Ordering kings $k \in N^+_T(u)$ by **minimum out-degree inside $T[N^+_T(u)]$** (`mode=1`) achieved **0/685 failures** on random $T^+$ ($m = 7, 8, 9$), but still failed on 6/500 relabelings of `Paley_7^+` ($\sum x = 5/3$) and 58/100 of `Paley_11^+` ($\sum x = 3/2$).
5. **Direct Canonical Scarf Proof on Source-Free Semicomplete Digraphs & Half-Integral Triangle-Free Reduction for $\alpha(D) \le 2$ (Proved, Theorem 4):**
   - On **all source-free semicomplete digraphs ($\alpha(D) = 1$, digons allowed)**, every QK is a singleton king, so for **every** preference profile $\{\prec_v\}$ the unique dominating BFS has $\sum x_Q = |K(D)| \ge 2$.
   - On **all source-free digraphs with $\alpha(D) \le 2$**, $A$ is a graph+loops incidence matrix with **no $C_3$ of size-2 QKs** (a triangle would form an independent set of size 3). By Balinski's half-integrality theorem, every BFS decomposes into singletons ($1$), disjoint edges ($1$), and odd cycles of length $\ge 5$ ($\ge 5/2$). Hence **$\sum x_Q < 2 \iff \sum x_Q = 1$ (a single dominating QK)**. Across 42,303 random + 1.92M SA steps ($n = 4..12$, oriented and with digons), **0** source-free $\alpha(D) \le 2$ digraphs had a QK intersecting all other QKs (`min_disjoint_partners >= 1`).

---

## Detailed Proofs

### Theorem 1 (Exact Existential Scarf Characterization)
**Statement.** For any finite digraph $D$, $\mathrm{val}_{\mathrm{FSQK}}(D) \le 1/2$ if and only if there exists a vertex-specific preference profile $\{\prec_v\}_{v \in V}$ admitting a Scarf dominating BFS $x$ of $Ax \le \mathbf{1}, x \ge 0$ with $\sum_{Q \in \mathcal{Q}(D)} x_Q \ge 2$.

**Proof.**
- $(\Leftarrow)$ If $x \ge 0$ satisfies $Ax \le \mathbf{1}$ and $W = \sum_Q x_Q \ge 2$, then $\mu(Q) := x_Q / W$ is a probability distribution on $\mathcal{Q}(D)$ with $\Pr_{Q \sim \mu}[v \in Q] = (Ax)_v / W \le 1/2$ for all $v \in V$.
- $(\Rightarrow)$ Let $x^*$ be an optimal basic feasible solution of the LP $\max \sum_Q x_Q$ subject to $Ax \le \mathbf{1}, x \ge 0$. By LP duality, $\sum_Q x^*_Q = 1 / \mathrm{val}_{\mathrm{FSQK}}(D) \ge 2$. Let $S = \mathrm{supp}(x^*)$ and let $T = \{v \in V : (Ax^*)_v = 1\}$ be the tight rows. Because $x^*$ is basic, the columns of the submatrix $A_{T, S}$ are linearly independent. Therefore, for every $S' \subseteq S$, the columns $A_{T, S'}$ must have at least $|S'|$ nonzero rows in $T$, so the bipartite incidence graph between $S$ and $T$ satisfies Hall's Marriage Condition. Let $\phi : S \hookrightarrow T$ be an injective matching with $\phi(Q) \in Q \cap T$ for all $Q \in S$. For each $v \in V$, choose $\prec_v$ so that:
  - All $Q \in S$ containing $v$ are strictly preferred over all $Q' \notin S$ containing $v$; and
  - If $v = \phi(Q_0)$ for the unique $Q_0 \in S$, then $Q_0$ is the $\prec_v$-minimum among $\{Q \in S : v \in Q\}$.
  Then every $Q_0 \in S$ is dominated at the tight row $v = \phi(Q_0)$, and every $Q' \notin S$ must intersect $T$ (otherwise $x^*_{Q'}$ could be increased, contradicting optimality of $x^*$) and is dominated at any $v \in Q' \cap T$. Thus $x^*$ is a Scarf dominating BFS with $\sum x^*_Q \ge 2$. $\blacksquare$

### Theorem 2 (Strong Scarf Universality for 2-Disjoint-QK Digraphs)
**Statement.** If $D$ admits two disjoint quasi-kernels $Q_1, Q_2 \in \mathcal{Q}(D)$ ($Q_1 \cap Q_2 = \emptyset$), then there exists $\{\prec_v\}_{v \in V}$ such that **every** Scarf dominating feasible solution $x$ satisfies $\sum_Q x_Q \ge 2$.

**Proof.** Since $Q_1 \cap Q_2 = \emptyset$, we may rank $Q_1$ strictly first at every $v \in Q_1$ and $Q_2$ strictly first at every $v \in Q_2$. Let $x$ be any dominating feasible solution. To dominate $Q_1$, there must exist a tight vertex $v_1 \in Q_1$ where every $Q \in \mathrm{supp}(x)$ containing $v_1$ satisfies $Q \succeq_{v_1} Q_1$; since $Q_1$ is strictly first at $v_1$, this forces $x_{Q_1} = 1$. Identically, $x_{Q_2} = 1$, so $\sum_Q x_Q \ge x_{Q_1} + x_{Q_2} = 2$. $\blacksquare$

### Theorem 3 (Symmetry Obstruction & Coordinated Cyclic `dom1 = 0` on `Paley_7^+`)
- **Automorphism Obstruction:** In $\mathrm{Paley}_7^+$, the affine group $\{x \mapsto a^2 x + b \pmod 7\}$ of order $21$ acts on kings and sinks simultaneously. The stabilizer of $q_v$ has order $3$ and acts transitively on $\{F_{v+1}, F_{v+2}, F_{v+4}\}$. Therefore, any isomorphism-invariant score assigns identical values to all three minimal QKs at $q_v$.
- **Coordinated Cyclic `dom1 = 0`:** Fix any bijection $\sigma : V(\mathrm{Paley}_7) \to \{0, \dots, 6\}$, and at each sink $q_v$ order minimal QKs $F_k \ni q_v$ ($k \in N^+(v)$) by smallest clockwise distance $(\sigma(k) - \sigma(v)) \bmod 7$. Suppose $F_k$ were #1 at all three of its sinks $q_v$ ($v \in N^-(k)$). Let $v_1 \in N^-(k)$ maximize $(\sigma(k) - \sigma(v)) \bmod 7$. The other two vertices $v_2, v_3 \in N^-(k)$ lie strictly clockwise between $v_1$ and $k$, so neither can lie in $N^+(v_1)$; hence $v_1$ is a sink of $\mathrm{Paley}_7[N^-(k)]$. Contradiction, since $\mathrm{Paley}_7[N^-(k)] \cong C_3$ has no sink. Thus no single QK is dominating for any of the $7! = 5040$ permutations $\sigma$. $\blacksquare$

### Theorem 4 (Direct Scarf Proof on Semicomplete Digraphs & $\alpha(D) \le 2$ Half-Integral Reduction)
- **Semicomplete ($\alpha(D) = 1$):** Every QK is a singleton king $\{k\}$. Any source-free semicomplete digraph has $|K(D)| \ge 2$ (if $k_1$ is a king, any king $k_2$ of $D[N^-(k_1)]$ reaches $k_1$ in 1 step and $N^+(k_1)$ in 2 steps, so $k_2 \neq k_1$ is a second king). Since the columns of $A$ are distinct standard basis vectors, $x_{\{k\}} = 1$ for all $k \in K(D)$ is the unique dominating BFS under **every** preference profile, giving $\sum x_Q = |K(D)| \ge 2$. $\blacksquare$
- **$\alpha(D) \le 2$ Reduction:** Every QK has size $1$ or $2$, so $Ax \le \mathbf{1}, x \ge 0$ is the fractional matching polytope of a graph with loops. By Balinski's theorem, every BFS $x$ is half-integral ($x_Q \in \{0, 1/2, 1\}$), decomposing into singletons ($1$), disjoint edges ($1$), and odd cycles of size-2 QKs. A 3-cycle $\{a, b\}, \{b, c\}, \{c, a\}$ of size-2 QKs would imply $\{a, b, c\}$ is an independent set of size $3$, contradicting $\alpha(D) \le 2$. Thus every odd cycle has length $\ge 5$ (weight $\ge 5/2$), so $\sum x_Q < 2 \iff \sum x_Q = 1$ (a single dominating QK). $\blacksquare$

---

## Exact Counterexample Summary Table

| Preference Order | Smallest / Exact Counterexample | `dom1` | Exact $\sum x_Q$ | Exact $\max P$ | Obstruction Mechanism |
| :--- | :--- | :---: | :---: | :---: | :--- |
| `Global_smallQ` | `GKTY-14` ($\mathrm{Paley}_7^+$, $n=14$) | $1$ | $1$ | $1$ | Globally best QK intersects all others |
| `P2a_cyclic_lex_asc` | Oriented sf ($n=8$, 6 QKs) | $\ge 1$ | $1$ | $1$ | Larger QK wins cyclic lex on shared vertices |
| `P4a_smallQ_cyclic_asc` | Relabeled `GKTY-14` ($n=14$) | $\ge 1$ | $1$ | $1$ | Independent sink shuffling clusters 3 sinks before 1 king |
| `P4b_smallQ_cyclic_desc` | Canonical `Paley_11^+` ($n=22$) | $0$ | $7/4$ | $4/7$ | 5-QK fractional blocking set despite `dom1 = 0` |
| Coordinated Cyclic $T^+$ | `Paley_7^+`, $\sigma=[3,1,6,4,0,2,5]$ | $0$ | $5/3$ | $3/5$ | 4-QK fractional blocking set (`1/3, 1/3, 1/3, 2/3`) on 4 tight sinks |
| Coordinated Cyclic $T^+$ | `Paley_11^+`, $\sigma=[0,4,3,7,10,1,2,5,8,9,6]$ | $0$ | $3/2$ | $2/3$ | 3-QK triangle (`1/2, 1/2, 1/2`) on 6 tight sinks |

---

## Artifacts
- `scratch/sqk-lane-scarf-cyclic/verify_all.py` — Exact `Fraction` verification of all theorems and counterexamples (exit code 0).
- `scratch/sqk-lane-scarf-cyclic/test_p1_p4.cpp` — C++17 Scarf solver benchmarking P1–P4 on `GKTY-14`, `Paley_11^+`, `C_9(1,4)`, `C_9(1,4)^+`.
- `scratch/sqk-lane-scarf-cyclic/stress_and_sa.cpp` — Relabeling stress tests, random $T^+$ ($m=7..9$), and random sf ($n=6..10$).
- `scratch/sqk-lane-scarf-cyclic/test_tplus_and_sa.cpp` — Coordinated cyclic & local-tournament-score $T^+$ tests + aggressive SA on `P4a` ($n=6..10$).
- `scratch/sqk-lane-scarf-cyclic/sa_alpha2.cpp` — SA search over $\alpha(D) \le 2$ source-free digraphs ($n=5..12$, 1.92M steps, 0 counterexamples).
- `scratch/sqk-lane-scarf-cyclic/check_gkty14_all_bfs.py`, `extract_witnesses.py`, `sa_smallest_ce.cpp` — Exhaustive BFS and witness extraction scripts.
