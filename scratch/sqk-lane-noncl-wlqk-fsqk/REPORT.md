# Attacking Surviving Universal FSQK Engines (`CL-Any-V` & `Direct-2Step-U ∪ A5-pruned`) and Non-CL Plain WLQK ($\ge 1/2$) Engines

All theorems, counterexamples, and exact LP certificates below are verified with 100% exact `Fraction` and integer arithmetic in `verify_all.py`. No tracked repository or Lean files were modified.

---

## Target 1 — Deep Adversarial Attack on `CL-Any-V` and `Direct-2Step-U ∪ A5-pruned` for Universal Full FSQK ($\le 1/2$)

### Theorem 1.1 (Complete Refutation of ALL `CL-Any-V` and `IS-CL-Any-V` Engines, Unpruned & $D$-Pruned)
1. **Compact $n = 6$ Strongly Connected Digon Witness `G6_CLAnyV_CE`:**
   Let $U = \{0, 1, 2\}$ induce a complete digon $K_3^{\leftrightarrow}$, $Q_0 = \{3, 4, 5\}$ be an independent set with $i \to q_i$ and back-arcs $q_i \to U \setminus \{i\}$ for each $i \in \{0, 1, 2\}$, and $w = (1/3, 1/3, 1/3)$ on $Q_0$. Then `G6_CLAnyV_CE` is strongly connected and source-free, `val_FSQK = Direct-2Step-U = 0`, yet **both unpruned `CL-Any-V` and unpruned `IS-CL-Any-V` achieve exact `2/3 > 1/2`**:
   - Pivoting on $u \in U$ deletes $U \cup \{q_u\}$, leaving $Q_0 \setminus \{q_u\}$ (unique QK, weight $2/3$, blocking $u$).
   - Pivoting on $q_i \in Q_0$ deletes $(U \setminus \{i\}) \cup \{q_i\}$, leaving $\{i\} \cup (Q_0 \setminus \{q_i\})$ where $Q_0 \setminus \{q_i\} \to i$, so the unique QK is $Q_0 \setminus \{q_i\}$ and $L_{\{q_i\}}(Q') = Q_0$ has weight $1$.
2. **Compact $n = 7$ Strongly Connected Digon Witness `G7_CLAnyV_pruned_CE` (Even with Arbitrary $D$-Pruning!):**
   On `adj = [70, 37, 19, 5, 9, 14, 7]` ($n = 7$, strongly connected, source-free, $Q_0 = \{4, 5, 6\}$, uniform $w = (1/3, 1/3, 1/3)$):
   - **ALL FOUR** engines — unpruned `CL-Any-V`, unpruned `IS-CL-Any-V`, $D$-pruned `CL-Any-V-pruned`, and $D$-pruned `IS-CL-Any-V-pruned` — as well as `A5-pruned`, reach only 4 of the 10 QKs of $D$, all with $|Q \cap Q_0| \ge 2$, giving **exact `2/3 > 1/2`**!
   - Meanwhile, `val_FSQK = Direct-2Step-U = 0` (via singletons $\{1\}, \{2\}$ and $\{1, 3\}$).

### Theorem 1.2 (Strongly Connected, Oriented, Sink-Free, Source-Free $n = 62$ Witness `D3_SC`)
Take `T32_A5_CE` ($|U| = 32, |Q_0| = 30$, optimal $w^*$ with $0 \notin \mathrm{supp}(w^*)$ and $12 \in \mathrm{supp}(w^*)$), and add back-arcs:
- $q_u \to 12$ for every $u \in \mathrm{supp}(w^*) \setminus \{12\}$, and
- $q_{12} \to 0$.

Then `D3_SC` is **oriented** (zero digons), **source-free**, **sink-free**, and **strongly connected** ($n = 62$), with:
- **True `val_FSQK(D3_SC, w*) = 317/884` ($< 1/2$)** (achieved via $q_1 \to 12 \to q_{12}$ saving $w^*(12) = 63/442$, also recovered by $D$-pruned `A5-pruned`).
- **Unpruned `CL-Any-V` = `443/884` ($> 1/2$)** and **Unpruned `IS-CL-Any-V` (over ALL independent sets $S \subseteq V(D)$!) = `443/884` ($> 1/2$):**
  *Proof:* For any independent set $S = S_U \cup S_Q$ whose deletion removes vertex $12$ from $H = D_3^{\mathrm{SC}} - N^+[S]$ (in particular whenever $S_Q$ contains any $q_u$ with $u \neq 12$), no vertex of $Q_0$ can 2-dominate any other vertex of $Q_0$ in $H$ (since $0 \notin \mathrm{supp}(w^*)$ and $12 \notin H$). Hence any $Q' \in \mathcal{Q}(H)$ with $Q' \cap U = \{y\}$ ($y \neq 12$) has $L_S(Q') \cap Q_0 \supseteq \{q_z : z \in \mathrm{supp}(w^*) \setminus N^+_{T_{32}}[y]\}$, giving weight $\ge 1 - \mathrm{val}_{\mathrm{CL1\text{-}WLQK}}(T_{32}) = 443/884 > 1/2$ (and $Q' \cap U = \emptyset$ gives $\ge 1 - 63/442 = 379/442$). The remaining $\le 64$ independent sets $S$ with $S_Q \subseteq \{q_{12}\}$ are checked exhaustively by exact `Fraction` arithmetic in `verify_all.py`, all giving $\ge 443/884$.
- **`Direct-2Step-U` alone = `443/884` ($> 1/2$)** and **Unpruned `A5` = `471/884` ($> 1/2$)** (proving that $D$-pruning in `A5-pruned` is **essential** for `Direct-2Step-U ∪ A5-pruned`!).

### Sole Surviving Universal FSQK Engine: `Direct-2Step-U ∪ A5-pruned` (with $D$-pruning)
- Survived **58,226** adversarial SA evaluations across oriented and digon digraphs ($n = 6..10$, max $= 1/3$), plus all benchmarks (`T32_A5_CE = 72/221`, `D3_SC = 317/884`, `G6_PL1 = 1/3`, `G6_CLAnyV_CE = 0`, `G7_CLAnyV_pruned_CE = 0`).

---

## Target 2 — Non-CL Proof Engines & Obstructions for Universal Plain WLQK ($\ge 1/2$)

### Theorem 2.1 (Unconditional Non-CL Plain WLQK $\ge 1/2$ for ALL Semicomplete Digraphs $\alpha(D) = 1$, incl. Digons & Sources)
Two independent 4-line non-CL proofs clear all semicomplete digraphs (including `T32` at $149/221$ and `T34` at $154/229$, where all CL lift engines failed):
1. **Bipartisan Set Proof:** Let $p^* \in \Delta(V)$ be an optimal mixed strategy of $M_{uv} = \mathbf{1}_{u \to v} - \mathbf{1}_{v \to u}$. If $x \in V \setminus N^{++}_D[u]$, then $u \not\to x$ and $N^+_D(u) \not\to x$; by semicompleteness, $x \to u$ and $x \to N^+_D(u)$ strictly (no digons), so $M_{x, \cdot} \ge M_{u, \cdot}$ with $M_{x, u} = 1 > 0 = M_{u, u}$. Hence every $u \in \mathrm{supp}(p^*)$ is a king of $D$, and $\sum_u p^*(u) w(N^+_D[u]) = \sum_v w(v) p^*(N^-_D[v]) \ge \frac{1}{2}$.
2. **Max-Out-Weight King Ascent (LP-free):** Perturb $w$ to $w_\epsilon > 0$; by the quadratic form $\sum_u w_\epsilon(u) w_\epsilon(N^+_D[u]) = \frac{1 + \sum w_\epsilon(u)^2}{2} + \sum_{u \leftrightarrow v} w_\epsilon(u)w_\epsilon(v) > \frac{1}{2}$, any $u^* \in \arg\max_u w_\epsilon(N^+_D[u])$ satisfies $w_\epsilon(N^+_D[u^*]) > \frac{1}{2}$ and MUST be a king (any $x \in V \setminus N^{++}_D[u^*]$ would satisfy $N^+_D[x] \supseteq N^+_D[u^*] \cup \{x\}$, contradicting maximality).

### Theorem 2.2 (Structural Non-CL Lemmas for $\alpha(D) \le 2$ and $B_{\mathrm{sub}}$)
- **Proposition 2.2A ($\alpha(D) \le 2$ Semicomplete-$I(u)$ Completion):** For any $\alpha(D) \le 2$ digraph $D$ and $w \in \Delta(V)$, the non-neighbor set $I(u) = V \setminus (N^+_D[u] \cup N^-_D(u))$ induces a semicomplete subdigraph. Picking a weighted king $z_u$ of $D[I(u)]$ yields an independent set $S_u = \{u, z_u\}$ (or $\{u\}$) with $w(N^+_D[S_u]) \ge w(N^+_D[u]) + \frac{1}{2} w(I(u))$, and $\sum_u w(u) w(N^+_D[S_u]) > \frac{1}{2}$. Whenever $u$ is a local king ($N^-_D(u) \subseteq N^{++}_D[u]$), $S_u \in \mathcal{Q}(D)$ automatically (sharp boundary: local kings can be empty at $n = 4$ on $C_4$).
- **Theorem 2.2B ($B_{\mathrm{sub}}$ Pure-Equilibrium Kernel Theorem):** For the skew-symmetric QK-subset domination game $B_{\mathrm{sub}}(Q_1, Q_2) = \mathbf{1}[Q_2 \subseteq N^+_D[Q_1]] - \mathbf{1}[Q_1 \subseteq N^+_D[Q_2]]$ on any finite loopless digraph $D$, if $N^+_D[Q] \neq V$, then for any $Q_0 \in \mathcal{Q}(D - N^+_D[Q])$ the lift $Q' = L_Q(Q_0) \in \mathcal{Q}(D)$ satisfies $Q \subseteq N^+_D[Q']$ and $Q' \not\subseteq N^+_D[Q]$, so $B_{\mathrm{sub}}(Q', Q) = +1$. Thus every pure equilibrium of $B_{\mathrm{sub}}$ is a 1-dominating kernel.

### Sharp Refutations of Candidate Non-CL Plain WLQK Engines
| Candidate Engine | Status | Smallest Exact Obstruction |
|---|---|---|
| `B_sub` (QK-Subset Bipartisan) | **Refuted** ($0$ fails $n \le 5$, 63,209 digraphs) | `G9_Bsub_CE` ($n = 9$, ori, sf, $\alpha = 2$, `adj=[268,385,42,162,199,130,296,64,28]`): exact `2/5 < 1/2` (true `2/3`) |
| `B_frac` (Fractional QK Bipartisan) | **Refuted** | $n = 4$ digons (`1/3`), $n = 5$ ori (`adj=[26,4,1,0,0]`, exact `2/5 < 1/2`) |
| `MaxIS-2Step` (pos. $w$) | **Refuted** ($0$ unif fails $n \le 5$) | $n = 5$ ($\alpha = 2$, `adj=[2,8,1,16,2]`, `w=[256,256,4,32,128]`): unique argmax $S^* = \{0,3\}$ blocked by $2 \to 0$ |
| `MaxIS-2Step ∪ CL1(MaxIS)` | **Refuted** | $n = 6$ ($\alpha = 2$, `adj=[50,20,49,32,4,23]`, `w=[193,177,141,12,153,10]`): exact `11/343 < 1/2` |

### Surviving Non-CL Universal Plain WLQK Engine: `Direct-2Step-1 ∪ CL1`
- $\mathcal{Q}_{\mathrm{D2\text{-}1}}(D) \cup \mathcal{Q}_{\mathrm{CL1}}(D)$ unconditionally clears all semicomplete digraphs ($\alpha = 1$, including `T32` and `T34`, since $\mathcal{Q}_{\mathrm{King}}(D) \subseteq \mathcal{Q}_{\mathrm{D2\text{-}1}}(D)$) and had **0 counterexamples** across exhaustive $n = 4$ (4,096 digraphs, min $= 2/3$), oriented SA $n = 6..10$ (22,038 evals, min $= 7/12$), and digon SA $n = 6..10$ (22,082 evals, min $= 3/5$).
