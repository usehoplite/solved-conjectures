# SQK Lane 262 Report: Independent Audit of Lane 259 & King-Pair / Weight-Peeling Attack on Oriented SC $\alpha(D) \le 2$ QK Half-Coverage

**Workspace directory:** `scratch/sqk-lane-audit-l259-and-kingpair-alpha2-fsp/`
**Verification suite:** `verify_all.py` (exact integer / `fractions.Fraction` arithmetic, 7/7 gates PASS, zero tracked repository files modified).

---

## Executive Summary

1. **Target 1 (Independent Audit of Lane 259 `sc_8a60b2448668bf9742a0cd1beebfdfb2a9f6254fef1da6c7b42eda9c081dc48f`):** All four audited components are **confirmed airtight**, with one directional notation clarification on Theorem 2.8:
   - **`D6*` & `D8` QK-$\Phi$ ($\mathrm{FSP}^*$) refutation & $|U| = 1 \implies M^- \neq \emptyset$ (Gate 1):** Exact `Fraction` Simplex independently confirms QK half-coverage LP $= 2/3$ and QK-$\Phi$ ($\mathrm{FSP}^*$) LP $= 5/6 < 1$ on `D6*`, and QK LP $= 2/3$ and QK-$\Phi$ LP $= 11/14 < 1$ on `D8`, together with the 3-line proof that $|U| = 1 \implies M^- \neq \emptyset$ in every source-free digraph.
   - **Theorem 2.7 (`G_9^KR` Sharpness of 1-Step King-Repair, Gate 2):** Independently verified in exact `Fraction` arithmetic: `G_9^KR` is oriented, SC, $\alpha(D) = 2$, bipartite-$\overline{D}$ ($\Delta(\overline{D}) = 4$); under $w_{\mathrm{KR}}$, $S = \{7\}$ is the unique IS-maximizer ($21/31$, $U = \{0\}$), all three King-Repair pairs $\{0, 1\}, \{0, 2\}, \{0, 3\}$ are QKs with exact coverage $14/31 < 1/2$, while $\{1, 4\} \in B \times M^-$ is a QK of coverage $2/3$ and exact QK LP $= \mathcal{K}(D)$ LP $= 2/3$.
   - **Theorem 2.8 (3-Pair $C_3$-Averaging Closure for $M^- \neq \emptyset$, Gate 3):** Re-derived via a complete 3-case algebraic proof ($M^-_0 = \emptyset$, $\deg^+_B(m^*) \ge 1$, $\deg^+_B(m^*) = 0$) and verified on 60/60 exact `Fraction` instances. **Precision finding:** the set $M^-_0$ required by the proof is $\{m \in M^- : \deg^-_B(m) = 0\}$ (vertices of $M^-$ receiving zero *in-arcs from* $B$, not zero out-arcs to $B$); the Lane 259 summary's $\deg^+_B(m) = 0$ is a directional notation typo.
   - **Proposition 3.1 ($|R| = 1$ One-Side-Direct Lemma) & `W_11^both` (Gate 4):** Re-derived and verified on 100/100 Strong-P SF-$W$ instances and on `W_11^both`: both sides $Q_0 = \{0, 3\}$ ($U_0 = \{9, 10\}$) and $Q_1 = \{1, 4\}$ ($U_1 = \{10\}$) produce exact $Y^{(0)} = (N^{++}_D[Q_R] \cap W) \setminus (N^+_D(Q_R) \cup N^-_D(Q_R) \cup N^{++}_D[Q_{\mathrm{keep}}]) = \{2, 5, 7\}$, inducing the kernel-free $C_3$ ($2 \to 5 \to 7 \to 2$), while SQK holds via $Q = \{0, 2\}$ ($|Q| = 2 \le 5$).

2. **Target 2 (New Structural & Quantitative Advances on Oriented SC $\alpha(D) \le 2$ QK Half-Coverage):**
   - **Theorem 2.9 (Exact 8-Vertex $\Delta(\overline{D}) = 3$ Refutation of 1-Step King-Repair QK-ness, Gate 5):** Constructed the 8-vertex oriented SC $\alpha(D) = 2$ witness `G_8^{noKR}` (`adj = [16, 68, 136, 34, 14, 87, 157, 59]`, $\overline{D} = K_{1,3}$, $\Delta(\overline{D}) = 3$, only 3 non-edges!) where $S = \{4\}$ is the unique IS-maximizer (coverage $1$), $U = \{0\}$ is a singleton, $B = \{1, 2, 3\} \cong C_3$, and **all three** King-Repair pairs $\{0, 1\}, \{0, 2\}, \{0, 3\}$ fail to be QKs (missing $5, 6, 7$ respectively), while singleton kings $\{5\}, \{6\}, \{7\} \in \mathcal{K}(D)$ achieve $2/3$.
   - **Theorem 2.10 (Universal Chvátal–Lovász Weight-Peeling & $|\mathrm{supp}(w)| \le 3$ Closure, Gate 6):** Proved unconditionally for **arbitrary** finite loopless digraphs (arbitrary $\alpha(D)$, arbitrary digons) that any vertex $x$ with $w(N^+_D(x)) \le w(x)$ gives an exact inductive reduction of $\max_{Q \in \mathrm{QK}(D)} w(N^+[Q]) \ge 1/2$ to $H = D - N^+_D[x]$. Consequently, every minimal counterexample $(D, w)$ to Universal FSP satisfies $w(N^+_D(x)) > w(x)$ for all $x \in V(D)$, $w(x) < 1/2$ for all $x$, $\sum_x w(x)^2 < 1/3$ (for oriented $D$), and $|\mathrm{supp}(w)| \ge 4$ (verified constructively on 120/120 arbitrary-$\alpha$ oriented digraphs).
   - **Theorem 2.11 (Exact King-Pair $\Psi$-Identity & $\Delta(\overline{D}) \le 3$ $|M^-_{0,0}| \le 2$ Structural Bound, Gate 6):** Proved that for every oriented $\alpha(D) \le 2$ digraph $D$ and $w \in \Delta(V)$, the weighted king-pair $Q_w(x) = \{x, k_w(x)\}$ satisfies the exact average identity $\sum_x w(x) w(N^+[Q_w(x)]) \ge \sum_x w(x)(w(N^+[x]) + \frac{1}{2} w(N_{\overline{D}}(x))) = \frac{1 + \sum_x w(x)^2}{2} \ge \frac{n+1}{2n}$. Moreover, when $\Delta(\overline{D}) \le 3$ and $B = N_{\overline{D}}(u^*) \cong C_3$, the fully non-adjacent subset $M^-_{0,0} = \{m \in M^- : N_{\overline{D}}(m) \supseteq B\}$ has $|M^-_{0,0}| \le 2$ and is a tournament on $\le 2$ vertices, hence always has an out-dominating vertex (so no `G_9^KR`-type obstruction can occur at $\Delta(\overline{D}) \le 3$).
   - **Adversarial SA & Exact Simplex Frontier for $\mathcal{K}(D)$ and WKP (Gate 7):** C++17 SA over $n = 7..14$ (minimizing $\mathrm{LP}(\mathcal{K}(D))$) never dropped below $\frac{n+1}{2n}$ (global minimum $4/7$ at $n = 8$, `adj = [224, 57, 27, 113, 64, 212, 134, 30]`), and 540,000 joint graph+weight SA mutations on the stronger Weighted King-Pair conjecture ($\max_{x : Q_w(x) \in \mathrm{QK}(D)} w(N^+[Q_w(x)]) \ge 1/2$) never dropped below `0.608197`. Full universal proof for arbitrary $\Delta(\overline{D}) \ge 3$ remains open.

---

## Section 1: Target 1 — Independent Audit of Lane 259

### 1.1 `D6*`, `D8`, QK-$\Phi$ ($\mathrm{FSP}^*$) Refutation, and $|U| = 1 \implies M^- \neq \emptyset$

For a finite loopless digraph $D = (V, A)$ and $w \in \Delta(V)$, define:
- **QK half-coverage (FSP dual):** $t_{\mathrm{cov}}(D) = \min_{w \in \Delta(V)} \max_{Q \in \mathrm{QK}(D)} w(N^+[Q])$.
- **QK-$\Phi$ coverage ($\mathrm{FSP}^*$ dual):** $t_{\Phi}(D) = \min_{w \in \Delta(V)} \max_{Q \in \mathrm{QK}(D)} \big(2 w(Q) + w(N^+(Q))\big)$.

Exact `Fraction` Simplex (Gate 1) independently confirms:
- **`D6*`** (`adj = [14, 20, 8, 2, 45, 1]`, $n = 6$, oriented, SC, $\alpha(D) = 2$, 4 QKs):
  - $t_{\mathrm{cov}}(\mathrm{D6^*}) = \frac{2}{3}$ (worst $w = (0, \frac{1}{3}, \frac{1}{3}, \frac{1}{3}, 0, 0)$).
  - $t_{\Phi}(\mathrm{D6^*}) = \frac{5}{6} < 1$ (worst $w = (0, \frac{1}{6}, \frac{1}{2}, \frac{1}{3}, 0, 0)$).
- **`D8`** (`adj = [60, 52, 8, 2, 108, 78, 143, 49]`, $n = 8$, non-oriented with digons, SC, $\alpha(D) = 2$, 7 QKs):
  - $t_{\mathrm{cov}}(\mathrm{D8}) = \frac{2}{3}$ (worst $w = (\frac{1}{3}, 0, 0, 0, \frac{1}{3}, 0, \frac{1}{3}, 0)$).
  - $t_{\Phi}(\mathrm{D8}) = \frac{11}{14} < 1$ (worst $w = (\frac{5}{14}, 0, 0, 0, \frac{1}{7}, \frac{2}{7}, \frac{3}{14}, 0)$).

**Proposition 1.1 ($|U| = 1 \implies M^- \neq \emptyset$).** *Let $D$ be any source-free loopless digraph and $S \in \mathrm{IS}(D)$ with uncovered set $U = V \setminus N^{++}[S] = \{u^*\}$. Then $M^- := \{m \in N^{++}(S) \setminus N^+[S] : m \to u^*\} \neq \emptyset$.*

*Proof.* Since $D$ is source-free, $u^*$ has an in-neighbor $v \to u^*$. Because $D$ is loopless and $U = \{u^*\}$, $v \notin U$. If $v \in N^+[S]$, then $u^* \in N^{++}[S]$, contradicting $u^* \in U$. Thus $v \in N^{++}(S) \setminus N^+[S] = M$, so $v \in M^-$. $\blacksquare$

### 1.2 Audit of Theorem 2.7 (`G_9^KR`)

On `G_9^KR` (`adj = [384, 260, 264, 258, 161, 193, 145, 270, 112]`, $n = 9$):
- Oriented, SC, $\alpha(D) = 2$, $\Delta(\overline{D}) = 4$, and $\overline{D}$ is bipartite with parts $X = \{1, 2, 3\}$ and $Y = \{0, 4, 5, 6, 7, 8\}$ (specifically, $K_{3, 4}$ between $\{1, 2, 3\}$ and $\{0, 4, 5, 6\}$).
- Under $w_{\mathrm{KR}} = (0, \frac{7}{31}, \frac{7}{31}, \frac{7}{31}, \frac{10}{93}, \frac{10}{93}, \frac{10}{93}, 0, 0)$, the unique IS-maximizer is $S = \{7\}$ with coverage $\frac{21}{31}$ and $U = \{0\}$, $B = N_{\overline{D}}(0) = \{1, 2, 3\} \cong C_3$, $M^- = \{4, 5, 6\} \cong C_3$.
- All three 1-step King-Repair pairs $\{0, 1\}, \{0, 2\}, \{0, 3\}$ are QKs, each with exact coverage $\frac{14}{31} < \frac{1}{2}$.
- The $B \times M^-$ pair $\{1, 4\} \in \mathcal{K}(\mathrm{G_9^{KR}})$ is a QK with coverage $\frac{2}{3}$, and exact `Fraction` Simplex confirms $t_{\mathrm{cov}}(\mathrm{G_9^{KR}}) = t_{\mathcal{K}}(\mathrm{G_9^{KR}}) = \frac{2}{3}$. **AIRTIGHT (Gate 2).**

### 1.3 Audit & Complete 3-Case Proof of Theorem 2.8 (3-Pair $C_3$-Averaging Closure)

**Theorem 2.8 (Lane 259, audited with exact directional notation).** *Let $D$ be an oriented SC digraph with $\alpha(D) \le 2$, $w \in \Delta(V)$, and $S \in \mathrm{IS}(D)$ maximizing $(w(N^+[S]), |N^+[S]|)$ lexicographically. Suppose $S \notin \mathrm{QK}(D)$, $u^*$ is a weighted king of the tournament $D[U]$ ($U = V \setminus N^{++}[S]$), $B = N_{\overline{D}}(u^*) = \{b_1, b_2, b_3\} \cong C_3$ ($b_1 \to b_2 \to b_3 \to b_1$), all three pairs $P_i = \{u^*, b_i\}$ ($i = 1, 2, 3$) are QKs, and $D[M^-_0]$ either is empty or has an out-dominating vertex $m^*$, where*
```math
M^-_0 := \{m \in M^- : N^-_D(m) \cap B = \emptyset\} = \{m \in M^- : \deg^-_B(m) = 0\}.
```
*Then $\max_{i \in \{1, 2, 3\}} w(N^+[P_i]) \ge \frac{1}{3} \sum_{i=1}^3 w(N^+[P_i]) \ge \frac{1}{2}$.*

*(Audit note: Lane 259's summary wrote $\deg^+_B(m) = 0$, which is a directional typo for $\deg^-_B(m) = 0$, i.e., zero arcs from $B$ to $m$.)*

*Proof.* Partition $V(D) = (N^+[u^*] \setminus U) \sqcup N^+_U[u^*] \sqcup U^- \sqcup B \sqcup M^-_0 \sqcup M^-_+$, where $U^- = U \cap N^-(u^*)$ and $M^-_+ = M^- \setminus M^-_0$ (every $m \in M^-_+$ has $\deg^-_B(m) \ge 1$; note $N^+[S] \subseteq (N^+[u^*] \setminus U) \sqcup B$ because $u^* \notin N^{++}[S]$ and $N^+[S] \cap U = \emptyset$). Set:
- $a_1 := w(N^+[u^*] \setminus U)$, $u_+ := w(N^+_U[u^*])$, $u_- := w(U^-)$,
- $\beta := w(B)$, $\gamma_0 := w(M^-_0)$, $\gamma_+ := w(M^-_+)$.

Then $a_1 + u_+ + u_- + \beta + \gamma_0 + \gamma_+ = 1$, $a_1 + \beta \ge w(N^+[S]) \ge \frac{1}{2}$, and $u_+ \ge u_-$ (since $u^*$ is a weighted king of $D[U]$). Counting how many $P_i = \{u^*, b_i\}$ 1-cover each vertex gives:
```math
L := \frac{1}{3} \sum_{i=1}^3 w(N^+[P_i]) = a_1 + u_+ + \frac{2}{3}\beta + \frac{1}{3} \sum_{m \in M^-_+} \deg^-_B(m)\, w(m) \ge a_1 + u_+ + \frac{2}{3}\beta + \frac{1}{3}\gamma_+.
```
Consider three exhaustive cases:
1. **$M^-_0 = \emptyset$ ($\gamma_0 = 0$):** Substituting $\gamma_+ = 1 - a_1 - \beta - u_+ - u_-$ gives
   ```math
   L \ge \frac{1}{3} + \frac{2}{3} a_1 + \frac{1}{3}\beta + \frac{2}{3} u_+ - \frac{1}{3} u_- = \frac{1}{3} + \frac{1}{3}(a_1 + \beta) + \frac{1}{3} a_1 + \frac{1}{3} u_+ + \frac{1}{3}(u_+ - u_-) \ge \frac{1}{3} + \frac{1}{6} = \frac{1}{2}.
   ```
2. **$M^-_0 \neq \emptyset$ with out-dominating $m^*$ having $\deg^+_B(m^*) \ge 1$:** Since $\deg^-_B(m^*) = 0$, every $b \in B$ has either $m^* \to b$ or $m^* b \in E(\overline{D})$. Without loss of generality $m^* \to b_1$. If $m^* b_2 \in E(\overline{D})$, take $T = \{m^*, b_2\}$; else $m^* \to b_2$, and if $m^* b_3 \in E(\overline{D})$, take $T = \{m^*, b_3\}$; else $m^* \to b_3$ and take $T = \{m^*\}$. In all subcases, $T \in \mathrm{IS}(D)$ covers $M^-_0 \cup B$, so $\gamma_0 + \beta \le w(N^+[T]) \le w(N^+[S]) \le a_1 + \beta$, hence $\gamma_0 \le a_1$. Substituting $\gamma_+ = 1 - a_1 - \beta - u_+ - u_- - \gamma_0$ gives
   ```math
   L \ge \frac{1}{3} + \frac{1}{3}(a_1 + \beta) + \frac{1}{3}(a_1 - \gamma_0) + \frac{1}{3} u_+ + \frac{1}{3}(u_+ - u_-) \ge \frac{1}{3} + \frac{1}{6} = \frac{1}{2}.
   ```
3. **$M^-_0 \neq \emptyset$ with out-dominating $m^*$ having $\deg^+_B(m^*) = 0$:** Then $m^*$ is non-adjacent to all three vertices of $B$, so all three pairs $\{m^*, b_i\}$ ($i = 1, 2, 3$) are independent. Averaging $w(N^+[\{m^*, b_i\}]) \le w(N^+[S]) \le a_1 + \beta$ over $i = 1, 2, 3$ yields
   ```math
   \gamma_0 + \frac{2}{3}\beta + \frac{1}{3}\sum_{m \in M^-_+} \deg^-_B(m)\, w(m) \le a_1 + \beta \implies \frac{1}{2}\gamma_0 + \frac{1}{6}\sum_{m \in M^-_+} \deg^-_B(m)\, w(m) \le \frac{1}{2} a_1 + \frac{1}{6}\beta.
   ```
   Therefore,
   ```math
   L - \frac{1}{2} = \frac{1}{2} a_1 + \frac{1}{2}(u_+ - u_-) + \frac{1}{6}\beta - \frac{1}{2}\gamma_0 + \sum_{m \in M^-_+} \left(\frac{\deg^-_B(m)}{3} - \frac{1}{2}\right) w(m)
   ```
   ```math
   \ge \frac{1}{2}(u_+ - u_-) + \sum_{m \in M^-_+} \frac{\deg^-_B(m) - 1}{2}\, w(m) \ge 0. \qquad \blacksquare
   ```

Verified on 60/60 exact `Fraction` instances (20 per branch) in Gate 3.

### 1.4 Audit of Proposition 3.1 ($|R| = 1$) & `W_11^both`

**Proposition 3.1 (Lane 259, $|R| = 1$ One-Side-Direct Lemma).** *If $D$ is source-free, $W \subsetneq V$ with $|V \setminus W| = 1$ (say $R = \{r\}$), and $(Q_0, Q_1)$ is a Strong-P pair of $D[W]$ (so $N^+_W[Q_0] \cup N^+_W[Q_1] = W$), then $U_i = V \setminus N^{++}_D[Q_i] = \emptyset$ for at least one $i \in \{0, 1\}$.*

*Proof.* Since $D$ is source-free and loopless, $r$ has an in-neighbor $w \in W$. Since $N^+_W[Q_0] \cup N^+_W[Q_1] = W$, $w \in N^+_W[Q_i]$ for some $i \in \{0, 1\}$, whence $r \in N^{++}_D[Q_i]$ and $U_i = \emptyset$. $\blacksquare$

On **`W_11^both`** (`adj = [240, 512, 304, 0, 165, 139, 0, 262, 1544, 1, 80]`, $W = \{0..7\}$, $R = \{8, 9, 10\}$):
- $D[W]$ is source-free, and $Q_0 = \{0, 3\}$, $Q_1 = \{1, 4\}$ form a disjoint Strong-P pair of $D[W]$ with $N^+_W[Q_0] \cup N^+_W[Q_1] = W$.
- Side 0 ($Q_0 = \{0, 3\}$): $U_0 = \{9, 10\}$ (independent, so $Q_R = \{9, 10\}$), $B = \{0\}$, $Q_{\mathrm{keep}} = \{3\}$, and $Y^{(0)} = (N^{++}_D[Q_R] \cap W) \setminus (N^+_D(Q_R) \cup N^-_D(Q_R) \cup N^{++}_D[Q_{\mathrm{keep}}]) = \{2, 5, 7\}$.
- Side 1 ($Q_1 = \{1, 4\}$): $U_1 = \{10\}$ ($Q_R = \{10\}$), $B = \{4\}$, $Q_{\mathrm{keep}} = \{1\}$, and $Y^{(0)} = \{2, 5, 7\}$.
- On both sides, $D[Y^{(0)}]$ is the kernel-free directed $C_3$ ($2 \to 5 \to 7 \to 2$), while SQK still holds via $Q = \{0, 2\}$ ($|Q| = 2 \le 5$). **AIRTIGHT (Gate 4).**

---

## Section 2: Target 2 — King-Pair & Weight-Peeling Advances on Oriented SC $\alpha(D) \le 2$ QK Half-Coverage

### 2.1 Theorem 2.9: Exact 8-Vertex $\Delta(\overline{D}) = 3$ Refutation of 1-Step King-Repair QK-ness (`G_8^{noKR}`)

**Theorem 2.9.** *Even at $\Delta(\overline{D}) = 3$ with $\overline{D} = K_{1,3}$ (only 3 non-edges!) and singleton uncovered set $U = \{u^*\}$, ALL THREE 1-step King-Repair pairs $\{u^*, b_i\}$ ($b_i \in B = N_{\overline{D}}(u^*) \cong C_3$) can fail to be quasi-kernels.*

*Proof (explicit witness `G_8^{noKR}`, verified in Gate 5).* Define $D$ on $V = \{0, 1, \dots, 7\}$ with adjacency bitmasks `adj = [16, 68, 136, 34, 14, 87, 157, 59]`:
- $\overline{D} = K_{1,3}$ with edges $\{0, 1\}, \{0, 2\}, \{0, 3\}$ only ($\Delta(\overline{D}) = 3$, $\alpha(D) = 2$).
- $0 \to 4$, $4 \to \{1, 2, 3\}$, $B = \{1, 2, 3\} \cong C_3$ ($1 \to 2 \to 3 \to 1$), $M^- = \{5, 6, 7\} \cong C_3$ ($5 \to 6 \to 7 \to 5$), $\{5, 6, 7\} \to \{0, 4\}$.
- Between $B$ and $M^-$: $3 \to 5$ and $5 \to \{1, 2\}$; $1 \to 6$ and $6 \to \{2, 3\}$; $2 \to 7$ and $7 \to \{3, 1\}$.

Under $w = (0, \frac{1}{3}, \frac{1}{3}, \frac{1}{3}, 0, 0, 0, 0)$, $S = \{4\}$ is the unique IS-maximizer (coverage $1$, every other IS $\le 2/3$), with singleton $U = \{0\}$. Yet:
- $N^{++}[\{0, 1\}] = V \setminus \{5\}$,
- $N^{++}[\{0, 2\}] = V \setminus \{6\}$,
- $N^{++}[\{0, 3\}] = V \setminus \{7\}$.

Thus none of the three King-Repair pairs is a QK. Meanwhile, $\{5\}, \{6\}, \{7\} \in \mathcal{K}(D)$ are singleton kings of coverage $2/3$, and exact `Fraction` Simplex gives $t_{\mathrm{cov}}(\mathrm{G_8^{noKR}}) = t_{\mathcal{K}}(\mathrm{G_8^{noKR}}) = \frac{2}{3}$. $\blacksquare$

### 2.2 Theorem 2.10: Universal Chvátal–Lovász Weight-Peeling & $|\mathrm{supp}(w)| \le 3$ Closure

**Theorem 2.10 (Universal Chvátal–Lovász Weight-Peeling).** *Let $D = (V, A)$ be ANY finite loopless digraph (arbitrary $\alpha(D)$, arbitrary digons) and $w \in \Delta(V)$. If there exists $x \in V(D)$ such that $w(N^+_D(x)) \le w(x)$, and $H = D - N^+_D[x]$ satisfies $\max_{Q_H \in \mathrm{QK}(H)} w(N^+_H[Q_H]) \ge \frac{1}{2} w(H)$, then $\max_{Q \in \mathrm{QK}(D)} w(N^+_D[Q]) \ge \frac{1}{2}$.*

*Proof.* If $H = \emptyset$, then $Q = \{x\}$ is a QK of $D$ with $w(N^+_D[x]) = 1 \ge \frac{1}{2}$. Otherwise let $Q_H \in \mathrm{QK}(H)$ satisfy $w(N^+_H[Q_H]) \ge \frac{1}{2} w(H) = \frac{1}{2}(1 - w(N^+_D[x]))$ (if $w(H) = 0$, take any QK $Q_H$ of $H$ via Chvátal–Lovász).
- **Case 1 ($Q_H \cap N^-_D(x) = \emptyset$):** Since $Q_H \subseteq V \setminus N^+_D[x]$, $Q = Q_H \cup \{x\}$ is an independent QK of $D$, and $N^+_D[x]$ is disjoint from $H$, so
  ```math
  w(N^+_D[Q]) = w(N^+_D[x]) + w(N^+_H[Q_H]) \ge w(N^+_D[x]) + \frac{1}{2}(1 - w(N^+_D[x])) = \frac{1}{2} + \frac{1}{2} w(N^+_D[x]) \ge \frac{1}{2}.
  ```
- **Case 2 ($Q_H \cap N^-_D(x) \neq \emptyset$):** Some $q \in Q_H$ has $q \to x$, so $Q = Q_H$ is already a QK of $D$ with $x \in N^+_D[Q_H]$, giving
  ```math
  w(N^+_D[Q_H]) \ge w(x) + w(N^+_H[Q_H]) \ge w(x) + \frac{1}{2}(1 - w(x) - w(N^+_D(x))) = \frac{1}{2} + \frac{w(x) - w(N^+_D(x))}{2} \ge \frac{1}{2}. \qquad \blacksquare
  ```

**Corollary 2.10a (Minimal Counterexample & $|\mathrm{supp}(w)| \le 3$ Closure).** *Every vertex-minimal counterexample $(D, w)$ to $\max_{Q \in \mathrm{QK}(D)} w(N^+[Q]) \ge \frac{1}{2}$ satisfies $w(N^+_D(x)) > w(x)$ for all $x \in V(D)$ (hence $w(x) < \frac{1}{2}$ for all $x$). For oriented $D$, $\sum_x w(x)^2 < \frac{1}{3}$ and $|\mathrm{supp}(w)| \ge 4$; in particular, every oriented digraph (arbitrary $\alpha(D)$) with $|\mathrm{supp}(w)| \le 3$ satisfies $\max_{Q \in \mathrm{QK}(D)} w(N^+[Q]) \ge \frac{1}{2}$.*

*Proof.* Summing $w(x) w(N^+_D(x)) > w(x)^2$ over $x \in V$ in an oriented digraph yields $\sum_x w(x)^2 < \sum_{u \to v} w(u) w(v) \le \frac{1 - \sum_x w(x)^2}{2}$, so $\sum_x w(x)^2 < \frac{1}{3}$. Since $\sum_{x \in \mathrm{supp}(w)} w(x)^2 \ge \frac{1}{|\mathrm{supp}(w)|}$ by Cauchy–Schwarz, $|\mathrm{supp}(w)| \ge 4$. $\blacksquare$

### 2.3 Theorem 2.11: Exact King-Pair $\Psi$-Identity & $\Delta(\overline{D}) \le 3$ $|M^-_{0,0}| \le 2$ Bound

**Theorem 2.11.** *Let $D$ be an oriented digraph with $\alpha(D) \le 2$ and $w \in \Delta(V)$. For each $x \in V$, let $Q_w(x) = \{x\}$ if $N_{\overline{D}}(x) = \emptyset$, and otherwise $Q_w(x) = \{x, k_w(x)\}$ where $k_w(x)$ is a weighted king of the tournament $D[N_{\overline{D}}(x)]$. Then:*
1. *(Exact King-Pair $\Psi$-Identity)*
   ```math
   \sum_{x \in V} w(x)\, w(N^+_D[Q_w(x)]) \ge \sum_{x \in V} w(x)\left(w(N^+_D[x]) + \frac{1}{2} w(N_{\overline{D}}(x))\right) = \frac{1 + \sum_{x \in V} w(x)^2}{2} \ge \frac{n+1}{2n}.
   ```
2. *($\Delta(\overline{D}) \le 3$ Non-Adjacent $M^-_{0,0}$ Bound)* *If $\Delta(\overline{D}) \le 3$ and $B = N_{\overline{D}}(u^*) = \{b_1, b_2, b_3\} \cong C_3$, then $M^-_{0,0} := \{m \in M^- : N_{\overline{D}}(m) \supseteq B\}$ satisfies $|M^-_{0,0}| \le 2$, induces a tournament on $\le 2$ vertices, and hence ALWAYS has an out-dominating vertex.*

*Proof.* (1) For each $x$, $k_w(x)$ is a weighted king of the tournament $D[N_{\overline{D}}(x)]$, so $w(N^+_{N_{\overline{D}}(x)}[k_w(x)]) \ge \frac{1}{2} w(N_{\overline{D}}(x))$, giving $w(N^+_D[Q_w(x)]) \ge w(N^+_D[x]) + \frac{1}{2} w(N_{\overline{D}}(x))$. In the double sum over unordered pairs $\{u, v\}$, every arc $u \to v$ contributes $w(u)w(v)(1 + 0) = w(u)w(v)$, every non-edge $uv \in E(\overline{D})$ contributes $w(u)w(v)(\frac{1}{2} + \frac{1}{2}) = w(u)w(v)$, and each diagonal term contributes $w(u)^2$, yielding $\frac{1 + \sum_u w(u)^2}{2}$.
(2) Each $b_i \in B$ already has $u^* \in N_{\overline{D}}(b_i)$, so $|N_{\overline{D}}(b_i) \setminus \{u^*\}| \le \Delta(\overline{D}) - 1 \le 2$. Since every $m \in M^-_{0,0}$ lies in $N_{\overline{D}}(b_1) \setminus \{u^*\}$, $|M^-_{0,0}| \le 2$, and because $\overline{D}$ is triangle-free, $M^-_{0,0} \subseteq N_{\overline{D}}(b_1)$ induces a tournament on $\le 2$ vertices, which trivially has an out-dominating vertex. $\blacksquare$

### 2.4 Adversarial Empirical Landscape for $\mathcal{K}(D)$ and WKP

| Test Suite | Scope | Exact / SA Minimum | Threshold |
| :--- | :--- | :--- | :--- |
| C++17 SA minimizing $\mathrm{LP}(\mathcal{K}(D))$ | $n = 7..14$, SC oriented $\alpha \le 2$ (bipartite + general TF $\overline{D}$) | $4/7 = 0.571429$ at $n = 8$ (`[224,57,27,113,64,212,134,30]`) | $\ge \frac{n+1}{2n}$ everywhere |
| C++17 SA minimizing `WKP` | $n = 7..12$, 540,000 joint graph+weight mutations | `0.608197` at $n = 11$ | $> 1/2$ everywhere |
| Exact `Fraction` Simplex (Gate 7) | `And(3)(8)`, `Petersen(10)`, `Grotzsch(11)`, `SA_tight_8v` | `And(3)`: $2/3$; `Petersen`: $3/4$; `Grotzsch`: $2/3$; `SA_tight_8v`: $4/7$ | $\mathrm{LP}(\mathcal{K}) \ge \frac{n+1}{2n}$, `WKP >= 1/2` |

**Open Frontier:** Proving $\max_{Q \in \mathcal{K}(D)} w(N^+[Q]) \ge \frac{1}{2}$ (or the stronger WKP conjecture $\max_{x : Q_w(x) \in \mathrm{QK}(D)} w(N^+[Q_w(x)]) \ge \frac{1}{2}$) universally for all oriented SC $\alpha(D) \le 2$ digraphs with arbitrary $\Delta(\overline{D}) \ge 3$ remains open, and by Proposition 2.5a + Lane 252 Theorem 5.4 would immediately seal 100% Universal $\alpha(D) \le 2$ FSP and Unconditional $\alpha(S) \le 2$ Sink-Part FSP Lifting.
