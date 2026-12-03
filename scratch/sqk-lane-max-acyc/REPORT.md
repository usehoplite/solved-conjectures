# Maximal Acyclic & Maximal KP Kernel Conjecture Investigation

## Summary Verdict

1. **Conjecture $Q_{\mathrm{maxAcyc}}$ ($\mathrm{val}(Q_{\mathrm{maxAcyc}}(D)) \ge 1/2$ for all finite loopless digraphs $D$) survives every stress-test with ZERO counterexamples** across all 32,768 $n=6$ tournaments, thousands of random tournaments ($n=7..12$), oriented graphs ($n=6..10$), general digraphs with 2-cycles ($n=6..10$), structured circulants/blow-ups (Paley$_7$, Paley$_{11}$, $C_{15}(1,2,4,8)$, $C_3[C_3]$, $C_5[C_3]$, etc.), and deep simulated annealing (tournaments up to $n=16$, oriented/general up to $n=10$).
2. **Strict Separation from Full $Q(D)$ (Exact Minimum Order $n=7$):**
   - On tournaments, $Q_{\mathrm{maxKP}}(T) = Q_{\mathrm{maxAcyc}}(T)$ (every kernel-perfect subtournament is transitive).
   - **Theorem 1:** For every tournament $T$ on $n \le 6$ vertices, $Q_{\mathrm{maxAcyc}}(T) = \mathrm{Kings}(T)$ (proved in 3 lines and exhaustively checked over all 32,768 $n=6$ tournaments).
   - **Sharpness at $n=7$:** On $n=7$, we construct an explicit tournament $T_7$ where vertex $0$ is a king yet $\{0\} \notin Q_{\mathrm{maxAcyc}}(T_7)$ (in fact $Q_{\mathrm{maxAcyc}}(T_7) = \{\{4\},\{5\},\{6\}\}$, while $\mathrm{val}(Q_{\mathrm{maxAcyc}}(T_7)) = 2/3 \ge 1/2$).
   - **Strict game-value gap:** $\mathrm{val}(Q_{\mathrm{maxAcyc}}(D)) < \mathrm{val}(Q(D))$ occurs strictly on tournaments ($n \le 9$, gap $0.016667$), oriented graphs (gap $0.083333$), and general digraphs (gap $0.133333$).
3. **Unconditional Structural & Lifting Theorems Proved:**
   - **Theorem 2 (Tournament Deletion Lifting & Monotonicity):** For every tournament $T$ and $v \in V(T)$, $Q_{\mathrm{maxAcyc}}(T - v) \subseteq Q_{\mathrm{maxAcyc}}(T) \cup N^+_T(v)$, with $v \in Q_{\mathrm{maxAcyc}}(T)$ whenever any $k$ is lost. Consequently, for ANY subset $X \subseteq V(T) \setminus Q_{\mathrm{maxAcyc}}(T)$, $Q_{\mathrm{maxAcyc}}(T - X) \subseteq Q_{\mathrm{maxAcyc}}(T)$, and in any minimal counterexample $(T, f)$ to $Q_{\mathrm{maxAcyc}}$ on tournaments, every $w \notin Q_{\mathrm{maxAcyc}}(T)$ must have $f(w) > 0$.
   - **Theorem 3 (General Vertex-Deletion Lifting & Single-$v$ Obstruction):** For every finite loopless digraph $D$, vertex $v$, and maximal acyclic $S'$ of $D - v$, $\mathrm{lift}_v(S') \in \{S', S' \cup \{v\}\}$ is always maximal acyclic in $D$ (zero distance-3 obstruction). However, for a single fixed $v$, $\mathrm{val}(\{K(\mathrm{lift}_v(S'))\})$ can drop to $0$ (already at $n=4$: $T - 0 = 1 \to 2 \to 3$ with $0 \to 1$, $2,3 \to 0$).
   - **Theorem 4 (Immediate Unconditional Families):** Every digraph with $\chi_{\mathrm{vec}}(D) \le 2$ (including all oriented graphs on $n \le 6$) satisfies $\mathrm{val}(Q_{\mathrm{maxAcyc}}(D)) \ge 1/2$; every digraph with $\chi_{\mathrm{kp}}(D) \le 2$ satisfies $\mathrm{val}(Q_{\mathrm{maxKP}}(D)) \ge 1/2$; and every 3-colorable digraph satisfies $\mathrm{val}(Q_{\mathrm{maxKP}}(D)) \ge 2/3$ and Quadratic LQK inside $Q_{\mathrm{maxKP}}(D)$.
4. **Complete Refutation of Greedy & Randomized Ordering Constructions:**
   - **$\mathrm{Exp}(f)$-Clock Greedy Maximal Acyclic $K(S)$ (`ExpHighF`) is REFUTED** on both general digraphs and tournaments via ordered "source-stealer" constructions:
     - **6-vertex general digraph** ($K_3^{\leftrightarrow}$ + 3 ordered source-stealers): exact $\mathbb{E} = 0.33399956 < 1/2$ for concrete positive weights $(10^9, 10^9, 10^9, 10^6, 10^3, 1)$, limit $1/3$ (generalizes to $1/m \to 0$ on $2m$ vertices).
     - **28-vertex tournament** ($\mathrm{Paley}_7$ + 21 ordered source-stealers): every single one of the $7! = 5040$ permutations of $\mathrm{Paley}_7$ yields exact coverage $3/7 < 1/2$ (generalizes to $O(\log k / k) \to 0$ on tournaments).
   - Six other ordering heuristics (`DecScore`, `IncScore` / sink-first, `SrcLock`, `AdaptGrd`, `UnifPerm`, `ExpLowF`) are also refuted $< 1/2$ on tournaments and oriented graphs ($n=7..10$).

---

## 1. Stress-Test Results for $\mathrm{val}(Q_{\mathrm{maxAcyc}}(D))$

All experiments are reproducible via `test_maxacyc.cpp`, `stress_test.cpp`, `probe_tourn_gap.cpp`, `probe_U_vs_W.cpp`, and `deep_sa_and_lifting.cpp`.

| Family / Search | Order $n$ | Instances / Steps | $\min \mathrm{val}(Q_{\mathrm{maxAcyc}})$ | Failures ($< 1/2$) |
|---|---|---|---|---|
| All labeled tournaments | $6$ | $32{,}768$ | $3/5 = 0.600000$ | $0$ |
| Random tournaments | $7..12$ | $1{,}980$ | $0.558642$ | $0$ |
| Random oriented digraphs | $6..10$ | $1{,}950$ | $0.625000$ | $0$ |
| Random general digraphs (2-cycles) | $6..10$ | $1{,}950$ | $0.666667$ | $0$ |
| Paley$_7$, Paley$_{11}$ | $7, 11$ | exact | $4/7 = 0.571429$, $6/11 = 0.545455$ | $0$ |
| Circulants $C_9(1,4), C_{10}(2,7), C_{11}(1,3,4,5), C_{13}(1,2,4,5,7,10), C_{15}(1,2,4,8)$ | $9..15$ | exact | $7/13 = 0.538462$ | $0$ |
| Lex products $C_3[C_3], C_3[K_3^{\leftrightarrow}], C_3[I_3], C_5[C_3]$ | $9, 15$ | exact | $8/15 = 0.533333$ | $0$ |
| Fast SA on tournaments | $10, 12, 14, 16$ | $10\times 1500$ to $5\times 250$ | $0.538495$ ($n=16$) | $0$ |
| Deep SA on oriented digraphs | $8, 9, 10$ | $10\times 1000$ to $5\times 200$ | $7/12 = 0.583333$ ($n=8$) | $0$ |
| Deep SA on general digraphs | $8, 9, 10$ | $10\times 1000$ to $5\times 200$ | $5/8 = 0.625000$ ($n=8$) | $0$ |

### Missing Kings & Game-Value Gap vs Full $Q(D)$
- On tournaments, $\{v\} \in Q_{\mathrm{maxAcyc}}(T)$ iff there exists a **transitive** subset $S' \subseteq N^+_T(v)$ with $N^-_T(v) \subseteq N^+_T(S')$.
- **Proof that $Q_{\mathrm{maxAcyc}}(T) = \mathrm{Kings}(T)$ for $n \le 6$:** If $N^+(v)$ is transitive, take $S' = N^+(v)$. Otherwise $|N^+(v)| \ge 3$, so $|N^-(v)| = n - 1 - |N^+(v)| \le 2$; picking one out-neighbor $w_u \in N^+(v)$ beating each $u \in N^-(v)$ gives a subset $S' \subseteq N^+(v)$ of size $\le 2$, which is automatically transitive and dominates $N^-(v)$.
- **Sharpness at $n=7$ (`Missing-king T_7`):** Vertices $0$, $A=\{1,2,3\}$ ($1\to 2\to 3\to 1$), $U=\{4,5,6\}$ ($4\to 5\to 6\to 4$), with $0 \to A$, $U \to 0$, $1 \to 4, 2 \to 5, 3 \to 6$, and the other 6 arcs from $U$ to $A$. Vertex $0$ is a king, but any transitive $S' \subseteq \{1,2,3\}$ misses some $a_i$ and is beaten by $u_i \in U$. Thus $Q_{\mathrm{maxAcyc}}(T_7) = \{\{4\},\{5\},\{6\}\}$ and $\mathrm{val}(Q_{\mathrm{maxAcyc}}(T_7)) = 2/3$.
- **Strict gap $\mathrm{val}(Q(D)) - \mathrm{val}(Q_{\mathrm{maxAcyc}}(D)) > 0$:** Observed on 1/600 random tournaments ($n=7..9$, gap $0.016667$), 10/600 random oriented graphs (max gap $0.083333$), and 7/600 random general digraphs (max gap $0.133333$).
- On tournaments, even though a vertex $w \in W = V \setminus Q_{\mathrm{maxAcyc}}(T)$ can beat up to $7/9$ of $U = Q_{\mathrm{maxAcyc}}(T)$ (found at $n=14$), SA minimizing $\mathrm{val}_W(U)$ (game value restricted to weights supported on $W$) never went below $3/5 = 0.600000$ ($n=8..14$).

---

## 2. Vertex-Deletion Lifting Analysis

For any finite loopless digraph $D$, vertex $v \in V(D)$, and maximal acyclic set $S'$ of $D - v$:
$$\mathrm{lift}_v(S') := \begin{cases} S' & \text{if } D[S' \cup \{v\}] \text{ contains a directed cycle,} \\ S' \cup \{v\} & \text{if } D[S' \cup \{v\}] \text{ is acyclic.} \end{cases}$$

1. **Zero Distance-3 Obstruction:** $\mathrm{lift}_v(S')$ is always inclusion-maximal acyclic in $D$, so $K(\mathrm{lift}_v(S')) \in Q_{\mathrm{maxAcyc}}(D)$ is always a valid quasi-kernel of $D$.
2. **Note on Case Analysis:** Contrary to a naive split on "$v$ has an in-neighbor in $S'$", $D[S' \cup \{v\}]$ can remain acyclic even when $v$ has in-neighbors in $S'$ (e.g., when $v$ is a sink in $D[S' \cup \{v\}]$ or fits into a topological order of $D[S']$). In that case $K(S' \cup \{v\})$ can differ from $K(S')$, though $S' \cup \{v\} \subseteq N^+_D[K(S' \cup \{v\})]$ always holds.
3. **Tournament Specialization (Theorem 2):** In a tournament $T$, $K(\mathrm{lift}_v(S')) = K(S')$ unless $v \to S'$, in which case $K(\mathrm{lift}_v(S')) = \{v\}$. Hence:
   $$Q_{\mathrm{maxAcyc}}(T - v) \subseteq Q_{\mathrm{maxAcyc}}(T) \cup N^+_T(v),$$
   and if $w \notin Q_{\mathrm{maxAcyc}}(T)$, then $Q_{\mathrm{maxAcyc}}(T - w) \subseteq Q_{\mathrm{maxAcyc}}(T)$. Iterating gives $Q_{\mathrm{maxAcyc}}(T - X) \subseteq Q_{\mathrm{maxAcyc}}(T)$ for every $X \subseteq V(T) \setminus Q_{\mathrm{maxAcyc}}(T)$.
4. **Obstruction to Fixed-$v$ Lifting:** For a single fixed $v$, $\mathrm{val}(\{K(\mathrm{lift}_v(S')) : S' \text{ max acyc in } D - v\})$ can be $0$ (e.g., on the 4-vertex tournament $1 \to 2 \to 3$ with $0 \to 1$ and $2,3 \to 0$, where $\mathrm{lift}_0(\{1,2,3\}) = \{1,2,3\}$ has $K = \{1\}$, missing $v = 0$). However, across 1,200 random digraphs ($n=6..8$), $\max_v \mathrm{val}(\mathrm{Lift}_v(Q_{\mathrm{maxAcyc}}(D-v))) \ge 0.588$ with 0 failures.

---

## 3. Refutation of Greedy & Randomized Ordering Constructions

All tested ordering-based constructions of a maximal acyclic set $S$ (greedily inserting $v$ iff $D[S \cup \{v\}]$ is acyclic, then returning $K(S)$) fail $< 1/2$:

- **`ExpHighF` ($\mathrm{Exp}(f)$-clock order, high-$f$ first):**
  - *6-vertex general digraph:* $A = \{0,1,2\} = K_3^{\leftrightarrow}$, $B = \{3,4,5\}$ with $3+i \to i$, $j \to 3+i$ ($j \neq i$), and $3+j \to 3+i$ ($j > i$). Under $f(0)=f(1)=f(2)=1/3 \gg f(3) \gg f(4) \gg f(5) > 0$, whichever $i \in A$ arrives first is stolen as source by $3+i$, while later $3+k$ ($k > i$) are blocked by 3-cycles $3+k \to 3+i \to i \to 3+k$. Exact rational verification (`verify_exp_refutations.py`) gives $\mathbb{E} = 0.33399956 < 1/2$ for $f \propto (10^9, 10^9, 10^9, 10^6, 10^3, 1)$ and limit $1/3$ (generalizing to $1/m \to 0$ on $2m$ vertices).
  - *28-vertex tournament:* $A = \mathrm{Paley}_7$ (uniform weight $1/7$) + 21 ordered source-stealers $z_1, \dots, z_{21}$ (one per transitive triangle $T_i$ of $\mathrm{Paley}_7$, with $z_i \to T_i$, $A \setminus T_i \to z_i$, $z_j \to z_i$ for $j > i$, weights $\epsilon_1 \gg \dots \gg \epsilon_{21}$). Every single one of the $7! = 5040$ permutations of $A$ yields exact coverage $3/7 < 1/2$ (generalizing to $O(\log k / k) \to 0$).
- **Other heuristics (`test_algorithms_and_lifting.cpp`, `attack_srclock_and_conjecture.cpp`):** `DecScore` ($0.469$), `IncScore` / sink-first ($0.000$), `SrcLock` ($0.270$ on $n=7$ tournaments, $0.001$ on $n=7$ oriented), `AdaptGrd` ($0.333$), `UnifPerm` ($0.477$), and `ExpLowF` ($0.000$) all fail $< 1/2$.

---

## 4. Status & Open Questions

- **Conjecture $Q_{\mathrm{maxAcyc}}$ ($\mathrm{val}(Q_{\mathrm{maxAcyc}}(D)) \ge 1/2$) and Conjecture $Q_{\mathrm{maxKP}}$ remain OPEN** — neither proved in full generality nor refuted (even on tournaments $n \ge 7$, where $\mathrm{val}(Q_{\mathrm{maxAcyc}}(T)) \ge 1/2$ is a clean, self-contained open target!).
- **Recommended next step:** Settle the **Tournament $Q_{\mathrm{maxAcyc}}$ Conjecture** first ($\forall$ tournament $T$ and $f \ge 0$, $\exists$ maximal transitive $S$ whose source $u$ has $f(N^+_T[u]) \ge f(V)/2$), leveraging Theorem 2 ($Q_{\mathrm{maxAcyc}}(T - X) \subseteq Q_{\mathrm{maxAcyc}}(T)$ for $X \subseteq V \setminus Q_{\mathrm{maxAcyc}}(T)$). No Lean files were edited.
