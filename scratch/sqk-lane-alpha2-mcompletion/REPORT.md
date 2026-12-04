# Lane 71 — $\alpha(D) \le 2$ Plain WLQK ($\ge 1/2$) & General Non-Adjacent $M(u)$-Completion

All theorems, counterexamples, and exact primal=dual LP certificates below are independently verified with exact `Fraction` and integer arithmetic in `scratch/sqk-lane-alpha2-mcompletion/verify_all.py`. No tracked repository or Lean files were modified.

---

## Target 1 — $\alpha(D) \le 2$ Plain WLQK ($\ge 1/2$, incl. Digons & Sources)

### 1.1 Unconditional Reduction to Strongly Connected $\alpha(D) \le 2$ (Theorem 1.1)
**Theorem 1.1 (Source-Component Reduction).** *Plain WLQK ($\ge 1/2$) for all finite loopless $\alpha(D) \le 2$ digraphs (allowing digons and sources) reduces unconditionally to strongly connected $\alpha(D) \le 2$ digraphs.*

**Proof.** Let $C_1 \subseteq V(D)$ be a source strong component of $D$ (no arc enters $C_1$ from $V \setminus C_1$). Apply Plain WLQK to $D[C_1]$ (with normalized weights $w|_{C_1}/w(C_1)$, or arbitrary weights if $w(C_1) = 0$) to obtain $Q_1 \in \mathcal{Q}(D[C_1])$ with $w(N^+_{C_1}[Q_1]) \ge \frac{1}{2} w(C_1)$. Since $\alpha(D[C_1]) \le 2$, $|Q_1| \in \{1, 2\}$:
1. **$|Q_1| = 2$:** Every $v \in V \setminus C_1$ must be adjacent to $Q_1$ (else $Q_1 \cup \{v\}$ is an independent set of size $3$). Because no arc enters $C_1$, $v \in N^+_D(Q_1)$. Thus $Q_1 \in \mathcal{Q}(D)$ and
   $$w(N^+_D[Q_1]) = w(N^+_{C_1}[Q_1]) + w(V \setminus C_1) \ge \frac{1}{2} w(C_1) + w(V \setminus C_1) \ge \frac{1}{2}.$$
2. **$|Q_1| = 1$, $Q_1 = \{u\}$:** Then $N^-_D(u) \subseteq C_1 \subseteq N^{++}_{C_1}[u] \subseteq N^{++}_D[u]$, and every $v \in V \setminus C_1$ lies in $N^+_D(u) \sqcup M_D(u)$. Hence
   $$\Phi_D(u) = w(N^+_D[u]) + \frac{1}{2} w(M_D(u)) \ge w(N^+_{C_1}[u]) + \frac{1}{2} w(V \setminus C_1) \ge \frac{1}{2},$$
   so Lane 70's In-King Completion Theorem (Theorem 1B.2) yields $S_u = \{u, x_u\} \in \mathcal{Q}(D)$ with $w(N^+_D[S_u]) \ge \Phi_D(u) \ge \frac{1}{2}$. $\square$

*(This strictly generalizes Lane 70's Corollary 1B.3 from sources/weak-sources to all non-strongly-connected $\alpha(D) \le 2$ digraphs.)*

### 1.2 2-Vertex Remainder Closure Theorem (Theorem 1.2)
**Theorem 1.2 (2-Vertex Remainder Closure).** *Let $D$ be any $\alpha(D) \le 2$ digraph, $w \in \Delta(V)$, and $S \in \mathcal{I}(D)$ any independent set with $w(N^+_D[S]) \ge 1/2$. Set $A := N^+_D[S]$ and $Z := V \setminus N^{++}_D[S]$. There are zero arcs from $A$ to $Z$, and:*
1. *If $Z = \emptyset$, then $S \in \mathcal{Q}(D)$ with $w(N^+_D[S]) \ge 1/2$.*
2. *If $D[Z]$ admits any 2-vertex quasi-kernel $Q_Z \in \mathcal{Q}(D[Z])$, then $Q_Z \in \mathcal{Q}(D)$ with $A \subseteq N^+_D(Q_Z)$ and $w(N^+_D[Q_Z]) \ge w(A) \ge 1/2$.*
3. *If $D[Z]$ admits a 1-vertex king $z \in Z$ with $A \cap M_D(z) = \emptyset$, then $\{z\} \in \mathcal{Q}(D)$ with $A \subseteq N^+_D(z)$ and $w(N^+_D[z]) \ge w(A) \ge 1/2$.*

**Proof.** No arc goes from $A = N^+_D[S]$ to $Z = V \setminus N^{++}_D[S]$ (otherwise that target lies in $N^{++}_D[S]$). Every $v \in V \setminus (Z \cup A) = N^{++}_D[S] \setminus N^+_D[S]$ has an in-neighbor $a \in A$. In Case (2), since $|Q_Z| = 2$ and $\alpha(D) \le 2$, every $a \in A$ is adjacent to $Q_Z$ and has no arc to $Z$, forcing $A \subseteq N^+_D(Q_Z)$; thus $Q_Z$ 2-dominates $Z$, 1-dominates $A$, and 2-dominates $V \setminus (Z \cup A)$ via $A$. Case (3) is identical since $A \cap M_D(z) = \emptyset$ and zero arcs $A \to z$ force $A \subseteq N^+_D(z)$. $\square$

### 1.3 Sharp Refutations of Candidate Proof Mechanisms for $\alpha(D) \le 2$
- **Refutation of $\Phi \ge 1/2$-Restricted `Canonical S_u` (`G7_canon_phi_CE`, $n = 7$, oriented, source-free, $\alpha = 2$):**
  `out = [{3,6}, {3,5}, {0,6}, {4}, {0,1}, {2,3}, {3,4}]`, with $w = (15826, 0, 36759, 8898, 15431, 0, 23086)/10^5$ and its strictly positive perturbation $w^+ = (w_i + 10^{-6})/\sum_j (w_j + 10^{-6}) > 0$. The only vertices with $\Phi(u) \ge 1/2$ are $u = 2$ ($\Phi \approx 0.8784$, $M(2)=\{1,3,4\}$, $x_2 = 3$, $\{2,3\}$ misses $5$) and $u = 5$ ($\Phi \approx 0.7283$, $M(5)=\{0,4,6\}$, $x_5 = 0$, $\{5,0\}$ misses $1$). Thus **0/2** vertices with $\Phi(u) \ge 1/2$ have a valid `Canonical S_u` even for strictly positive $w > 0$. (However, unconstrained `Canonical S_u` succeeds at $u=0$, $S_0=\{0,1\}$, coverage $\approx 0.8457$, and flexible $\Phi \ge 1/2$ completion succeeds at $\{2,4\}$, coverage $\approx 0.9110$.)
- **Refutation of Bipartisan-Pair $(p^*, q_u^*)$ QK Validity:** Fails at $n = 5$ (`out = [{4}, {0,2}, {3}, {}, {1}]`, `bad_pairs = [(3, 0)]`; 22/400 random $\alpha \le 2$ digraphs $n = 5..10$; also fails on `G7_canon_phi_CE` at `(2, 3)` and `(5, 0)`).
- **Refutation of `argmax_{S in I(D)} (w(N^+[S]), |N^{++}[S]|)` QK Validity:** Fails even on strongly connected $\alpha \le 2$ digraphs (25/19,405 random SC $\alpha \le 2$ at $n = 5..14$).
- **Refutation of 2-QK Cover for King-Free $\alpha = 2$:** Disconnected $\mathrm{Paley}_7 \sqcup \mathrm{Paley}_7$ (and 1-arc-each-way SC bridges between two $\mathrm{Paley}_7$'s) are king-free $\alpha = 2$ digraphs requiring 3 QKs to cover $V$.

### 1.4 Surviving $\alpha(D) \le 2$ Constructive Engines & Remaining Open Subcase
- **Unconstrained `Canonical S_u` (over all $u \in V$):** **0 failures** across exhaustive $n = 4$ (3,861) and oriented $n = 5$ (43,168, `min = 3/5`), 600,000 SA evals (`min = 0.6027`), and 900,000 SA evals minimizing valid-count (`min_valid = 1`, `found_zero = 0`).
- **Flexible $\Phi \ge 1/2$ Completion (`flex_phi`):** **0 failures** across exhaustive $n = 5$ and 600,000 SA evals (`min = 0.6030`).
- **Exact Remaining Open Subcase for Unconditional $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$:** Strongly connected $\alpha = 2$ digraphs in Theorem 1.2 Subcase 2B, where for every good IS $S$ ($w(N^+[S]) \ge 1/2$) with $Z = V \setminus N^{++}[S] \neq \emptyset$, every QK of $D[Z]$ is a 1-vertex king $z$ with $N^+[S] \cap M(z) \neq \emptyset$.

---

## Target 2 — General Non-Adjacent $M(u)$-Completion Beyond CL / A5 / Direct-2Step

For any digraph $D$ and $u \in V(D)$, let $M(u) := V \setminus N_D[u]$. Define:
- **Unpruned `M-Completion(D)`:** all valid QKs $Q = \{u\} \cup Q_M \in \mathcal{Q}(D)$ with $u \in V(D)$ and $Q_M \in \mathcal{Q}(D[M(u)])$.
- **$D$-Pruned `M-Completion(D)`:** all valid QKs $Q' \subseteq \{u\} \cup Q_M$ obtained by pruning vertices of $\{u\} \cup Q_M$ already 2-dominated in $D$ by the remainder.

### 2.1 Sharp Refutation of Unpruned `M-Completion` Alone for Full FSQK ($\le 1/2$)
- **`G4_MComp_FSQK_CE` ($n = 4$, source-free with digon $1 \leftrightarrow 2$):** `out = [{3}, {0,2}, {0,1}, {}]`. Unpruned `M-Completion` outputs only $\{1, 3\}$ and $\{2, 3\}$ (both forced to include sink $3 \in M(1) = M(2)$), giving exact **`val_FSQK = 1 > 1/2`** at $w = (0, 0, 0, 1)$, whereas true $\mathrm{val}_{\mathrm{FSQK}} = 1/2$.
- **`G5_MComp_FSQK_CE` ($n = 5$, oriented, strongly connected, source-free, sink-free, $\alpha = 2$):** `out = [{4}, {0,4}, {1,4}, {1,2}, {3}]`. Unpruned `M-Completion` outputs only $\{0, 2\}$ and $\{0, 3\}$ (both contain $0$), giving exact **`val_FSQK = 1 > 1/2`** at $w = (1, 0, 0, 0, 0)$, whereas true $\mathrm{val}_{\mathrm{FSQK}} = 1/2$.
- **Both `D-pruned M-Completion` alone AND `M-Completion ∪ CL1`** recover all 4 QKs on both `G4_MComp_FSQK_CE` and `G5_MComp_FSQK_CE`, achieving exact **`1/2`**.

### 2.2 New Universal Survivors Clearing `D35`, `D68`, Exhaustive $n \le 5$, and Deep SA
| Engine | Problem | `D35` ($n=35$) | `D68` ($n=68$) | `G4`/`G5` | Exhaustive $n \le 5$ | Deep SA ($n=5..12$) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`M-Completion` (unpruned)** | Plain WLQK ($\ge 1/2$) | **PASS `149/221`** (33 QKs) | — | — | **0 fails** ($n=4$: 4,096; $n=5$ ori: 59,049 $\times 5$, `min=3/5`) | **0/150k fails** (`min=0.610`) |
| **`M-Completion` (unpruned)** | Full FSQK ($\le 1/2$) | — | **PASS `72/221`** ($Q_0$-seed $q_1$) | **REFUTED `1 > 1/2`** | **REFUTED** (24/2,401 sf $n=4$) | **REFUTED** (65/150) |
| **`D-pruned M-Completion` (alone)** | Full FSQK ($\le 1/2$) | — | **PASS `72/221`** (even $U$-seed `12`) | **PASS `1/2`** | **0 fails** (2,401 sf $n=4$) | **0/60k fails** (`max=0.4998`) |
| **`M-Completion ∪ CL1`** | Full FSQK ($\le 1/2$) | — | **PASS `72/221`** | **PASS `1/2`** | **0 fails** (2,401 sf $n=4$) | **0/108k fails** (`max=0.4999`) |

Additionally, across all 4,096 $n=4$ digraphs, all 59,049 oriented $n=5$ digraphs, and 200,000 SA evaluations ($n=5..12$), `M-Completion(G)` was **never empty** (`min_size = 1`).
