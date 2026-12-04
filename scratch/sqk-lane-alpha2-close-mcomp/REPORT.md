# SQK Lane Report: $\alpha(D) \le 2$ Subcase 2B Analysis & `M-Completion` / `$D$-Pruned M-Completion`

All scripts and exact integer/`Fraction` verification checks live under `scratch/sqk-lane-alpha2-close-mcomp/`, verified by `python3 scratch/sqk-lane-alpha2-close-mcomp/verify_all.py`. Zero tracked repository or Lean files were modified.

---

## Target 1 — Strongly Connected $\alpha(D) = 2$ Subcase 2B (Plain WLQK $\ge 1/2$, incl. Digons & Sources)

In Lane 73 (`thr_d6646196eb7c41ec9fdeb1ad237075cc`), Plain WLQK $\ge 1/2$ for all $\alpha(D) \le 2$ digraphs was reduced unconditionally to strongly connected $\alpha(D) = 2$ Subcase 2B: given an independent set $S \in \mathcal{I}(D)$ with $A := N^+_D[S]$ satisfying $w(A) \ge 1/2$, $B := N^{++}_D[S] \setminus A$, and $Z := V \setminus (A \cup B) \neq \emptyset$ (so zero arcs go from $A$ to $Z$), every QK of $D[Z]$ is a 1-vertex king $z$ with $A_0 := A \cap M_D(z) \neq \emptyset$ (where $A_1 := A \setminus A_0 \subseteq N^+_D(z)$ and $D[A_0]$ is semicomplete).

### 1.1 Proved Unconditional Closures in Subcase 2B

**Theorem 1.3 (Subcase 2B Singleton-Seed & 1-Dominator / $|A_0| \le 2$ Closure, incl. digons & sources).**
Let $D$ be a finite loopless digraph with $\alpha(D) \le 2$, $w \in \Delta(V(D))$, and $(S, A, B, Z, z, A_0, A_1)$ a Subcase 2B configuration.
1. **(Non-Adjacent Singleton Seed):** If $S = \{s\}$ and $z \in M_D(s)$, then $Q = \{s, z\} \in \mathcal{Q}(D)$ with $w(N^+_D[Q]) \ge w(A) \ge 1/2$.
   *Proof:* $\{s, z\}$ is independent, $N^{++}_D[s] = A \cup B$, $N^{++}_D[z] \supseteq N^{++}_{D[Z]}[z] = Z$, and $N^+_D[\{s, z\}] \supseteq N^+_D[s] = A$. $\square$
2. **(1-Dominator / $|A_0| \le 2$ Closure):** If $D[A_0]$ admits a 1-dominating vertex $a^* \in A_0$ (i.e., $A_0 \subseteq N^+_D[a^*]$ — in particular whenever $|A_0| \le 2$, or $D[A_0]$ is transitive / has a weak source), then $Q = \{z, a^*\} \in \mathcal{Q}(D)$ with $A \subseteq N^+_D[Q]$ and hence $w(N^+_D[Q]) \ge w(A) \ge 1/2$.
   *Proof:* $a^* \in M_D(z)$, so $\{z, a^*\}$ is independent. Every $v \in Z$ lies in $N^{++}_D[z]$. Since $A_1 \subseteq N^+_D(z)$ and $A_0 \subseteq N^+_D[a^*]$, we have $A = A_1 \cup A_0 \subseteq N^+_D[\{z, a^*\}]$. Because every $b \in B$ has an in-neighbor in $A$, $B \subseteq N^+_D(A) \subseteq N^{++}_D[\{z, a^*\}]$. Thus $N^{++}_D[\{z, a^*\}] = V$ and $w(N^+_D[\{z, a^*\}]) \ge w(A) \ge 1/2$. $\square$
3. **(Strict-Positivity Reduction):** Since $\max_{Q \in \mathcal{Q}(D)} w(N^+_D[Q]) < 1/2$ is a strict inequality, any counterexample $(D, w)$ perturbs to a strictly positive counterexample $w^+ > 0$ on the same digraph $D$.

Constructive verification in `verify_all.py`: 3,281 singleton-nonadjacent closures and 5,343 1-dominator $A_0$ closures across 4,000 random $\alpha \le 2$ digraphs (0 failures).

### 1.2 Sharp Refutations of Direct $\{z, a\}$ Subcase 2B Closure

Theorem 1.3(2) is **sharp at $|A_0| = 3$**: the direct $\{z, a\}$ ($a \in A_0$) closure fails both QK-validity (at $n = 8, |A_0| = 3$) and weight $\ge 1/2$ (at $n = 12, |A_0| = 5$), even when $S$ is the unique $\arg\max_{I \in \mathcal{I}(D)} w(N^+_D[I])$.

- **`G8_Sub2B_CE` ($n = 8$, oriented, strongly connected, source-free, sink-free, $\alpha = 2$, $|A_0| = 3$):**
  Vertices $0 = s$, $A_0 = \{1, 2, 3\} = C_3$ ($1 \to 2 \to 3 \to 1$), $B = \{4, 5, 6\} = C_3$ ($4 \to 5 \to 6 \to 4$), $7 = z$, with $z \to s \to A_0$, $a_i \to b_i$, $b_i \to a_j$ ($j \neq i$), and $b_i \to \{s, z\}$. With $w(a_i) = 1/3$ (others $0$): $S = \{0\}$ has $w(A) = 1$, $Z = \{7\}$, and **all three** pairs $\{7, a_i\}$ fail to be QKs (missing $b_{i-1}$). The true QKs are the three 1-vertex kings $\{4\}, \{5\}, \{6\}$, each achieving exact **`2/3 > 1/2`**.
- **`G12_Sub2B_W_CE` ($n = 12$, oriented, strongly connected, source-free, sink-free, $\alpha = 2$, $|A_0| = 5$):**
  Vertices $0 = s$, $A_0 = \{1..5\} = C_5(1,2)$, $B = \{6..10\} = C_5(1,2)$, $11 = z$, with $z \to s \to A_0$, $a_i \to b_i$ (and $a_i, b_j$ non-adjacent for $j \neq i$), $b_i \to \{s, z\}$. With $w(a_i) = 7/50$ ($w(A_0) = 7/10$) and $w(b_i) = 3/50$ ($w(B) = 3/10$): $S = \{0\}$ is the **unique** $\arg\max_{I \in \mathcal{I}(D)} w(N^+_D[I])$ (`7/10` vs next best `33/50`), $Z = \{11\}$, and **every** $\{11, a_i\}$ ($a_i \in A_0$) fails QK validity **and** has exact weight **`12/25 = 0.48 < 1/2`**, while the true QK $\{b_0, a_3\}$ achieves exact **`33/50 = 0.66 > 1/2`**.

### 1.3 Empirical Stress-Tests for $\alpha(D) \le 2$ Survivors
- **High-Chromatic Triangle-Free Non-Edge Graphs** (`test_structured_alpha2.cpp`, 20k trials each, oriented & digons): `Canonical S_u`, `flex_phi`, and Plain WLQK had **0 / 60,000 failures** on $\overline{\text{Petersen}}$ ($n = 10$, `min = 0.6964`), $\overline{\text{Grötzsch}}$ ($n = 11$, `min = 0.7273`), and $\overline{K_{5,5}}$ ($n = 10$, `min = 0.6912`).
- **MWU-LP SA on $\alpha \le 2$ `M-Completion`** (`probe_rules_and_alpha2_lp.cpp`, 360k SA evals, $n = 7..12$, oriented & digons): **0 failures, 0 empty instances**, `min_WLQK = 0.5965`.
- **Remaining open subcase for unconditional $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$:** Strongly connected $\alpha(D) = 2$ Subcase 2B where $D[A_0]$ has no 1-dominating vertex ($|A_0| \ge 3$ and $D[A_0]$ contains a directed 3-cycle).

---

## Target 2 — Settling `M-Completion` (Plain WLQK) & `$D$-Pruned M-Completion` (Full FSQK)

Recall `M-Completion(D)` consists of all $Q \in \mathcal{Q}(D)$ of the form $Q = \{u\} \cup Q_M$ for some $u \in V(D)$ and $Q_M \in \mathcal{Q}(D[M_D(u)])$, where $M_D(u) := V(D) \setminus N_D[u]$.

### 2.1 New Proved Universal & Class Theorems

**Theorem 2.1 (Out-Kernel Inclusion & Kernel-Perfect WLQK $= 1$).**
For any finite loopless digraph $D$ and any out-kernel $K$ of $D$ ($K$ independent, $N^+_D[K] = V(D)$), we have $K \in \text{M-Completion}(D)$ via **every** seed $u \in K$.
*Proof:* For any $u \in K$, $K \setminus \{u\} \subseteq M_D(u)$ is independent. Every $v \in M_D(u)$ is non-adjacent to $u$ and 1-dominated by $K$, hence 1-dominated by $K \setminus \{u\}$. Thus $K \setminus \{u\}$ is an out-kernel (hence a QK) of $D[M_D(u)]$, and $\{u\} \cup (K \setminus \{u\}) = K \in \mathcal{Q}(D)$. $\square$
- *Corollary:* On every digraph admitting an out-kernel (all kernel-perfect, acyclic, bipartite, symmetric, and odd-cycle-free digraphs), `M-Completion(D)` is non-empty and achieves exact Plain WLQK $= 1$.

**Theorem 2.2 (Single-Blocker `M-Completion` Lemma & Girth $\ge 4$ Corollary).**
For any finite loopless digraph $D$ and any vertex $u \in V(D)$, let $B(u) := N^-_D(u) \setminus N^{++}_D[u]$.
1. If $B(u) = \emptyset$ (any source, weak source, or 1-vertex king), then $\{u\} \cup Q_M \in \mathcal{Q}(D)$ for every $Q_M \in \mathcal{Q}(D[M_D(u)])$.
2. If $B(u) = \{b\}$ and $N^-_D(b) \cap M_D(u) \neq \emptyset$, pick $x \in N^-_D(b) \cap M_D(u)$ and any $Q_1 \in \mathcal{Q}(D[M_D(u)] - N^+_{M_D(u)}[x])$. Setting $Q_M = \{x\} \cup Q_1$ if $Q_1 \cap N^-_{M_D(u)}(x) = \emptyset$ and $Q_M = Q_1$ otherwise gives $Q_M \in \mathcal{Q}(D[M_D(u)])$ with $b \in N^{++}_D[Q_M]$, hence $\{u\} \cup Q_M \in \mathcal{Q}(D)$.
- *Corollary:* In any girth $\ge 4$ digraph (no digons or directed 3-cycles), $B(u) = N^-_D(u)$ for every $u$; thus every girth $\ge 4$ digraph with $\delta^-(D) \le 1$ has `M-Completion(D) != empty` (specifically at every minimum-in-degree vertex).

**Theorem 2.3 (Source-Component Reduction for `M-Completion` Non-Emptiness).**
If $C_1$ is a source strong component of $D$ (no arcs from $V \setminus C_1$ into $C_1$) and `M-Completion(D[C_1]) != empty`, then `M-Completion(D) != empty`.
*Proof:* Let $u \in C_1$ and $Q_1 \in \mathcal{Q}(D[M_{C_1}(u)])$ satisfy $\{u\} \cup Q_1 \in \mathcal{Q}(D[C_1])$. Let $R := M_D(u) \setminus (C_1 \cup N^{++}_{D[M_D(u)]}[Q_1])$ and pick $Q_2 \in \mathcal{Q}(D[R])$. Since there are zero arcs from $V \setminus C_1$ into $C_1$ and $R \cap N^+_D[Q_1] = \emptyset$, $Q_M := Q_1 \cup Q_2$ is an independent QK of $D[M_D(u)]$, and $\{u\} \cup Q_M \in \mathcal{Q}(D)$. $\square$

**Theorem 2.4 (Exact $T_{32}[12 \leftarrow H]$ Blowup Equivalence).**
In Lane 66's 32-vertex tournament $T_{32}$ (blowup `[1,1,5,5,1,1,5,5,3,5]` of $T_{10}$ with $z = 4 \mapsto 12 \notin K_{\mathrm{in}}(T_{32})$), the exact LP weights give `val_CL1(T32) = 441/884 < 1/2`, `w32(N^+[12]) = 149/221`, and `W_4 = w32(12) = 63/442`, so the coverage **strictly outside** vertex `12` is:
$$w_{32}(N^+_{T_{32}}[12] \setminus \{12\}) = \frac{149}{221} - \frac{63}{442} = \frac{235}{442} > \frac{1}{2}, \qquad 1 - \frac{235}{442} = \frac{207}{442} < \frac{1}{2}.$$
Because $T_{32}$ is a tournament (no digons), for any finite loopless digraph $H$ replacing vertex `12` (with weight `63/442` distributed arbitrarily over $H$), $S \subseteq H$ is a QK of $T_{32}[12 \leftarrow H]$ iff $S \in \mathcal{Q}(H)$, and $M_{T_{32}[12 \leftarrow H]}(u) = M_H(u)$ for every $u \in H$. Consequently:
- $T_{32}[12 \leftarrow H]$ refutes `M-Completion` (Plain WLQK) — and $(T_{32}[12 \leftarrow H])^+$ refutes $U$-seeded `$D$-pruned M-Completion` (Full FSQK) — **if and only if `M-Completion(H) = empty`**.
- In particular, **no** $T_{32}[12 \leftarrow H]$ blowup with `M-Completion(H) != empty` (including $C_4, C_5, G_5, G_7, H_6, C_4 \vee C_4$, and all 59,031 oriented circulants up to $n = 19$) can refute `M-Completion` or `$D$-pruned M-Completion`.

### 2.2 Sharp Obstructions & Large-Scale Survival Sweeps
- **`H6_Invisible_QK` ($n = 6$, oriented, strongly connected):** $0 \to 2 \to 4 \to 1$, $1 \to 3 \to 5 \to 0$, $3 \to 0$, $2 \to 1$. The minimum-size QK $\{0, 1\} \in \mathcal{Q}(H_6)$ is **not** in `M-Completion(H_6)` (proving `M-Completion` is a strict subset of $\mathcal{Q}(D)$ even for minimum-size QKs), while `|M-Completion(H_6)| = 3`.
- **`G6_U_empty` ($n = 6$, oriented, strongly connected, source-free, sink-free, $Q_0 = \{0,1,2\}$, $U = \{3,4,5\}$):** Out-neighbors `0:[3,4], 1:[4,5], 2:[3,5], 3:[1,5], 4:[2,3], 5:[0,4]`. Every $u \in U$ has $M_D(u) = \emptyset$ and $B_D(u) \neq \emptyset$, so **$U$-seeded `M-Completion` (unpruned & $D$-pruned) is EMPTY (0 QKs)**, and **single-order greedy $D$-pruning** fails FSQK at exact `1 > 1/2`. By contrast, **all-$V$-seeded `$D$-pruned M-Completion`** (enumerating all inclusion-minimal $D$-pruned subsets) clears `G6_U_empty` at exact `1/3 <= 1/2`.
- **Non-Emptiness & Survival Sweeps (0 empty instances, 0 CEs):**
  - **All 59,031 oriented circulants ($n = 5..19$):** `empty = 0` (`sweep_circulant_mcomp.cpp`).
  - **Targeted SA minimizing `|M-Completion(D)|`** ($n = 6..12$, oriented & digons, 1.2M evals): `min_mcomp = 1`, `empty = 0` (`sa_empty_mcomp_targeted.cpp`).
  - **Source-free SA minimizing valid seeds** ($n = 6..12$, 720k evals): `min_valid_seeds >= 3` (sf oriented), `>= 2` (sf digons) (`sa_kill_all_seeds.cpp`); on **source-free girth $\ge 4$** ($n = 7..12$, 216k evals): `min_valid_seeds >= 4` (`test_sf_girth4_mcomp.cpp`).
  - **MWU-LP SA on `M-Completion` Plain WLQK** ($n = 6..11$, oriented & digons, 576k evals): **0 CEs**, `min_WLQK = 0.5969` (`attack_mcomp_wlqk.cpp`).
  - **MWU-LP SA on all-$V$ `$D$-pruned M-Completion` Full FSQK** ($n = 6..10$, oriented & digons, 360k evals, complete minimal pruning): **0 CEs**, `max_val = 0.4860 < 1/2` (`attack_dpruned_mcomp_fsqk.cpp`).
