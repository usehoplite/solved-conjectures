# SQK Lane 205 — Independent Audit of Lane 203, Generalized Partial-Drop ($\Delta^- \le 2$), and Unified $z_1$-Closure for $K_2 + K_1$

All results below are derived from first principles and verified in exact integer / `fractions.Fraction` arithmetic in `verify_all.py` (4/4 suites PASS, exit 0, zero tracked repository or Lean files modified).

---

## Summary of Verdicts and New Theorems

| Target | Item | Verdict / Result | Exact Verification |
|---|---|---|---|
| **Target 1 (Audit of L203)** | Thm 3.2A'' (Unconditional Outcome II) | **PARTIAL / OVERSTATED -> REPAIRED** (missing 2 sharp hypotheses: $N^-(v^*) \ne \emptyset$ and $D[V \setminus K(D)]$ semicomplete) | 4 sharp 4v counterexamples (`W1_C4`, `W2_SC_a2_K1`, `W3_SC_a2_K2`, `W4_SemiB_NonSF`); Repaired Thm 3.2A'' **1,000/1,000 PASS** (incl. 114 $\alpha \ge 3$, 962 digons, 124 sinks) |
| **Target 1 (Audit of L203)** | Thm 2.1 (Unconditional JSS Sink-Deletion) | **100% AIRTIGHT** (coin $\theta_z = 0$ if $s_z=0$ else $\min(1,(1/2-r_z)/s_z)$ matches L202) | **50/50** exact `Fraction` lifts (39 with $p_z > 1/2$, 24 with $s_z = 0$) |
| **Target 1 (Audit of L203)** | Thm 2.2 ($\Delta^- \le 2$ Partial-Drop Digon JSS Lift) | **100% AIRTIGHT** (critical $x \in N^+(a_1)\setminus N^+[a_2]$ gives $\ge \frac{1}{2}(1-p_1)+\frac{1}{2}(\frac{1}{2}) \ge \frac{1}{2}$) | **50/50** exact `Fraction` lifts (41 strictly non-MIC, 8 empty $D_i$) |
| **Target 1 (Audit of L203)** | Thm 3.1 ($K_2 + K_1$ $P'$-SoS + $Q^*$ Closure) | **100% AIRTIGHT** (explicit $U(2)=\{v^*\}$ $M$-penalty identity $(1-\alpha)(1-\beta)+\alpha\beta \le 1/2$) | 500/500 randomized 0-FP SoS + exact $M$-penalty identity PASS |
| **Target 2 ($\Delta^- \le 2$ JSS)** | **NEW Thm 2.A** (Generalized Partial-Drop $(A_1, A_2)$ JSS Lift) | **PROVED** — lifts JSS for ANY disjoint independent $A_1, A_2$ with $A_1 \subseteq N^+(A_2)$, $A_2 \subseteq N^+(A_1)$, $D - N^+[A_i]$ SF (works on **purely oriented** 2-in-reg SC!) | **60/60** exact `Fraction` lifts (30 purely oriented 2-in-reg SC + 30 general $\Delta^- \le 2$ SC) |
| **Target 2 ($\Delta^- \le 2$ JSS)** | **NEW Thm 2.B** (Covered-Source Partial-Drop Digon JSS Lift) | **PROVED** — handles sources $S_2 \subseteq N^+(a_1)$ in $D - N^+[a_2]$ via conditional $Q'_2 = Q_2 \cup S_2$ | **16/16** exact `Fraction` lifts (incl. $n=5$ digon escaper) |
| **Target 3 ($|V \setminus K| \le 3$)** | **NEW Thm 3.1++** (Unified $z_1$-Closure for $K_2 + K_1$) | **PROVED** — drops BOTH $N_1 = \emptyset$ (via semicomplete $\tilde{S} = P \setminus N[z_1]$) AND $A_1 \subseteq N^-(0)$ (via $\{x, 0\}$) | Seals **200/200 (100.0%)** remaining-subcase $K_2 + K_1$ (up from 174/200 = 87.0% in L203); exact JSS $\min t^* = 1/2$ |

---

## Target 1: Independent Audit of Lane 203 (`sc_54a7383d4db8f4c056758e22707a8ce75ad92d5aa3001086a8470557902ed058`)

### 1.1 Theorem 3.2A'' (Unconditional Outcome II) — PARTIAL / OVERSTATED, Repaired & Proved

**Audited Claim (Lane 203):** For *any* finite loopless digraph $D$ (arbitrary $\alpha(D)$, digons, sinks), any $v^* \in V(D)$, and any $S \subseteq V(D)$ with $v^* \in \bigcap_{b \in S} U(b)$, there always exists $w \in K(D) \setminus \{v^*\}$ with $N^-(w) \cap S = \emptyset$.

**Audit Catch (4 Sharp 4-Vertex Refutations):** The unconditioned claim is **false** whenever either (i) $D[V(D) \setminus K(D)]$ is not semicomplete, or (ii) $N^-(v^*) = \emptyset$ ($D$ is not source-free). All four sharp 4-vertex witnesses are verified in `verify_all.py`:
1. **`W1_C4`** ($n=4$, SC, oriented, $\alpha=2$): arcs `[(0,1),(1,2),(2,3),(3,0)]`. Here $K(D) = \emptyset$, $S = \{0\}$, $v^* = 3 \in U(0)$, and no king exists at all.
2. **`W2_SC_a2_K1`** ($n=4$, SC, $\alpha=2$, $|K|=1$): arcs `[(0,1),(0,2),(1,0),(2,3),(3,1)]`. Here $K(D) = \{0\}$, $v^* = 0 \in K(D)$, $S = \{2\} \subseteq B$, and $K(D) \setminus \{v^*\} = \emptyset$.
3. **`W3_SC_a2_K2`** ($n=4$, SC, $\alpha=2$, $|K|=2$): arcs `[(0,1),(1,2),(1,3),(2,0),(3,1)]`. Here $K(D) = \{0, 1\}$, $B = \{2, 3\}$ (a single non-edge $\{2,3\}$!), $v^* = 0$, $S = \{3\} \subseteq B$ ($U(3)=\{0\}$), and the unique other king $w=1$ has $3 \to 1$, so $N^-(1) \cap S = \{3\} \ne \emptyset$.
4. **`W4_SemiB_NonSF`** ($n=4$, semicomplete-$B$, non-SF): arcs `[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(3,1),(3,2)]`. Here $K(D) = \{0\}$, $B = \{1,2,3\}$ is semicomplete, $v^* = 0$ is a source ($N^-(0) = \emptyset$), $S = \{1,2,3\}$, and $K(D) \setminus \{v^*\} = \emptyset$.

**Theorem 3.2A''-Repaired (Exact Sharp Statement):**
Let $D$ be a finite loopless digraph (arbitrary $\alpha(D)$, arbitrary digons and sinks) such that $D[B]$ is **semicomplete** where $B := V(D) \setminus K(D)$. Let $v^* \in V(D)$ satisfy $N^-(v^*) \ne \emptyset$ (automatic if $D$ is source-free), and let $S \subseteq V(D)$ satisfy $v^* \in \bigcap_{b \in S} U(b)$ (which forces $S \subseteq B$). Then there exists $w \in K(D) \setminus \{v^*\}$ with $N^-(w) \cap S = \emptyset$.

**5-Line Proof:**
1. Let $R := \{u \in V(D) \setminus \{v^*\} : N^-(u) \cap S = \emptyset\}$ and $R_2 := \{x \in R : d_D(x, v^*) \le 2\}$.
2. Since $N^-(v^*) \ne \emptyset$ and any $b \in S$ with $b \to u \to v^*$ would contradict $v^* \in U(b)$, we have $\emptyset \ne N^-(v^*) \subseteq R_2$.
3. Suppose for contradiction that $R \cap K(D) = \emptyset$. Then $R_2 \subseteq R \subseteq B$, so $D[R_2]$ is a non-empty semicomplete digraph and hence has a Landau king $w^* \in R_2$.
4. We show $w^* \in K(D)$, contradicting $w^* \in R_2 \subseteq B$:
   - $d_D(w^*, v^*) \le 2$ (by $w^* \in R_2$) and $d_D(w^*, x) \le 2$ for all $x \in R_2$ ($w^*$ is a king of $D[R_2]$).
   - For $x \in R \setminus R_2$: $d_D(x, v^*) \ge 3$, so $x$ has no arc to $N^-(v^*)$; since $x, N^-(v^*) \subseteq B$ and $D[B]$ is semicomplete, every $u \in N^-(v^*)$ satisfies $u \to x$. If $w^* \in N^-(v^*)$ then $w^* \to x$; otherwise $w^* \to u \to v^*$ for some $u \in N^-(v^*)$, giving $w^* \to u \to x$.
   - For $x \in V(D) \setminus (R \cup \{v^*\}) = N^+(S) \setminus \{v^*\}$: pick $b \in S \subseteq B$ with $b \to x$. Since $w^* \in R \subseteq B$ has $b \not\to w^*$, either $w^* = b \to x$ or (by semicompleteness of $B$) $w^* \to b \to x$.
5. Thus $w^* \in K(D)$, contradiction. Hence $R \cap K(D) \ne \emptyset$. $\blacksquare$

Verified on **1,000/1,000** source-free semicomplete-$B$ digraphs (114 with $\alpha \ge 3$, 962 with digons, 124 with sinks).

---

### 1.2 New Theorem 2.1 (Unconditional `JointStrongSim` Sink-Deletion) — 100% AIRTIGHT

**Theorem 2.1:** Let $D$ be a finite loopless source-free digraph and $z \in V(D)$ a sink ($N^+(z) = \emptyset$). Then $D' = D - z$ is source-free, and $\mathrm{JSS}(D') \implies \mathrm{JSS}(D)$.

**Proof:** Deleting a sink removes no in-arcs of $V(D')$, so $D'$ is source-free. Let $\mu'$ be a JSS distribution on $\mathcal{Q}(D')$. Partition $\mathcal{Q}(D')$ into:
- $E_{\mathrm{hit}} = \{Q : N^-(z) \cap Q \ne \emptyset\}$ (prob $p_z$): keep $Q$ ($z \in N^+(Q)$);
- $E_{\mathrm{forced}} = \{Q \notin E_{\mathrm{hit}} : z \notin N^{\le 2}[Q]\}$ (prob $r_z$): output $Q \cup \{z\}$ (independent since $z$ is a sink and $N^-(z) \cap Q = \emptyset$);
- $E_{\mathrm{opt}} = \{Q \notin E_{\mathrm{hit}} : z \in N^{\le 2}[Q]\}$ (prob $s_z = 1 - p_z - r_z$): output $Q \cup \{z\}$ with prob $\theta_z$, else $Q$.

Since $D$ is source-free, fix any $u \in N^-(z)$. Whenever $u \in N^+[Q]$, either $u \in Q$ ($Q \in E_{\mathrm{hit}}$) or $w \to u \to z$ ($z \in N^{\le 2}[Q]$), so $Q \notin E_{\mathrm{forced}}$. Hence $r_z \le 1 - \Pr_{\mu'}[u \in N^+[Q]] \le 1/2$. Setting
```math
\theta_z := \begin{cases} 0 & \text{if } s_z = 0, \\ \min\!\left(1,\, \dfrac{\tfrac{1}{2} - r_z}{s_z}\right) & \text{if } s_z > 0 \end{cases}
```
gives $\theta_z \in [0, 1]$ (consistent with Lane 202's repaired Digon-Kernel coin for $K = \{z\}$), $\Pr[z \in Q'] = r_z + \theta_z s_z \le 1/2$, and $\Pr[z \in N^+[Q']] = p_z + r_z + \theta_z s_z \ge 1/2$ (equal to $1$ if $s_z = 0$ or $\theta_z = 1$, and $p_z + 1/2 \ge 1/2$ otherwise). Since $N^+(z) = \emptyset$, all marginals on $V(D')$ are unchanged. $\blacksquare$

Verified on **50/50** exact `Fraction` lifts (39 with $p_z > 1/2$, 24 with $s_z = 0$).

---

### 1.3 New Theorem 2.2 ($\Delta^- \le 2$ Partial-Drop Digon `JointStrongSim` Lift) — 100% AIRTIGHT

**Theorem 2.2:** Let $a_1 \leftrightarrow a_2$ be a digon in a finite loopless source-free digraph $D$ with $|N^-(a_i) \setminus N^+[a_i]| \le 1$ (automatic when $\Delta^-(D) \le 2$) and $D_i = D - N^+[a_i]$ source-free for $i = 1, 2$ (allowing $D_i = \emptyset$). Then $\mathrm{JSS}(D_1) \wedge \mathrm{JSS}(D_2) \implies \mathrm{JSS}(D)$.

**Audit Check:** In Branch $i$, sample $Q_i \sim \mu_i$ on $D_i$ and set $Q'_i = Q_i \cup (\{a_i\} \setminus N^+(Q_i))$. Independence is automatic (no $a_i \to Q_i$ since $N^+[a_i]$ was deleted; no $Q_i \to a_i$ when $a_i$ is kept). If $a_i$ is dropped, its unique external in-neighbor $u_i \in Q_i$ 1-covers $a_i$ and 2-covers all of $N^+(a_i)$, so $Q'_i \in \mathcal{Q}(D)$. Since $p_i := \Pr_{\mu_i}[u_i \in Q_i] \le 1/2$, we have $\Pr[a_i \in Q'_i] = 1 - p_i \ge 1/2$.
- For every $v \in V(D)$: $\Pr[a_1 \in Q'] = \frac{1}{2}(1-p_1) + 0 \le \frac{1}{2}$ (since $a_1 \in N^+(a_2)$ is deleted in Branch 2), symmetrically for $a_2$, and $\le \frac{1}{2}$ for $v \notin \{a_1, a_2\}$.
- For the **critical coverage case** $x \in N^+(a_1) \setminus N^+[a_2]$: in Branch 1, $a_1 \in Q'_1 \implies x \in N^+(a_1) \subseteq N^+[Q'_1]$ (prob $\ge 1 - p_1 \ge 1/2$); in Branch 2, $x \in V(D_2)$ so $\Pr[x \in N^+[Q'_2]] \ge 1/2$. Average: $\ge \frac{1}{2}(1-p_1) + \frac{1}{2}\cdot\frac{1}{2} \ge \frac{1}{2}$. All other vertex classes ($a_1, a_2$, $V(D_1)\cap V(D_2)$, $N^+(a_1)\cap N^+(a_2)$, $N^+(a_2)\setminus N^+[a_1]$) are $\ge 1/2$ by the same bound. $\blacksquare$

Verified on **50/50** exact `Fraction` lifts (41 strictly non-mutual-in-covered, 8 with empty $D_i$).

---

### 1.4 New Theorem 3.1 ($K_2 + K_1$ $P'$-SoS + $Q^*$ Closure) — 100% AIRTIGHT (with Explicit $U(2)=\{v^*\}$ $M$-Penalty Proof)

Under Lane 203's hypotheses ($z_1 \in U(0) \cap U(1)$, $m(z_1) \le \frac{1}{2} m(M)$, $N_1 = K_P \setminus N[z_1] = \emptyset$, $A_1 = N^-(z_1) \cap K_P \subseteq N^-(0)$), the 4-line Farkas contradiction holds cleanly. Our audit explicitly verified the subtle $U(2) = \{v^*\}$ ($m(v^*) > \frac{1}{2} m(M)$) edge case in $P'$-SoS:
- Because $B \subseteq N^+[Q^*]$ and $m(Q^*) \le m(z_1) \le \frac{1}{2} m(M)$, the Farkas inequality on $Q^*$ forces $p(0) + p(1) + p(2) < \frac{1}{2} p(P)$, hence $\alpha := p(2)/p(P') < 1/2$.
- Letting $\beta := m(v^*)/m(M) \in [1/2, 1]$, since $z_1 \ne v^*$ we have $m(z_1) \le (1-\beta) m(M)$, so the average $M$-penalty on $P'$ is at most
```math
(1-\alpha)(1-\beta) m(M) + \alpha \beta m(M) = \left(\frac{1}{2} + \frac{1}{2}(1 - 2\alpha)(1 - 2\beta)\right) m(M) \le \frac{1}{2} m(M).
```
Thus $P'$-SoS holds unconditionally even when $U(2) = \{v^*\}$. Theorem 3.1 is **100% airtight** (and strictly strengthened in Target 3 below).

---

## Target 2: Pushing $\Delta^- \le 2$ `JointStrongSim`

### New Theorem 2.A (Generalized Partial-Drop $(A_1, A_2)$ `JointStrongSim` Lift)

**Theorem 2.A:** Let $D$ be a finite loopless source-free digraph with $\Delta^-(D) \le 2$ (more generally, $|N^-(a) \setminus N^+[A_i]| \le 1$ for all $a \in A_i$). Suppose $A_1, A_2 \subseteq V(D)$ are two **disjoint non-empty independent sets** such that:
1. $A_2 \subseteq N^+(A_1)$ and $A_1 \subseteq N^+(A_2)$ (mutually 1-covering — e.g., the alternating halves of any chordless even directed cycle $C_{2k}$, generalizing digons at $k=1$);
2. $D_1 = D - N^+[A_1]$ and $D_2 = D - N^+[A_2]$ are source-free (allowing empty).

Then $\mathrm{JSS}(D_1) \wedge \mathrm{JSS}(D_2) \implies \mathrm{JSS}(D)$.

**Proof:**
1. **Automatic degree bound in $\Delta^- \le 2$:** Every $a \in A_1$ has an in-neighbor $b \in A_2 \subseteq N^+(A_1) \subseteq N^+[A_1]$, so $d^-(a) \le 2 \implies |N^-(a) \setminus N^+[A_1]| \le 1$ (and symmetrically for $A_2$).
2. **Lifted QK in Branch $i$:** Sample $Q_i \sim \mu_i$ on $D_i$ and set $Q'_i := Q_i \cup (A_i \setminus N^+(Q_i))$.
   - *Independence:* $Q_i$ and $A_i$ are independent, no $A_i \to Q_i$ (deleted), and no $Q_i \to (A_i \setminus N^+(Q_i))$ by definition.
   - *2-reachability:* Every $v \in V(D_i)$ is 2-reached by $Q_i$. For each $a \in A_i$: if $a \in Q'_i$ then $a$ 1-covers $N^+[a]$; if $a \notin Q'_i$ then some $u \in Q_i$ has $u \to a$, so $u$ 1-covers $a$ and 2-covers $N^+(a)$.
3. **Marginals (50/50 mixture of Branch 1 and Branch 2):**
   - For each $a \in A_i$, $|N^-(a) \setminus N^+[A_i]| \le 1 \implies \Pr[a \in Q'_i] \ge 1 - 1/2 = 1/2$.
   - $\Pr[v \in Q'] \le 1/2$: for $v \in A_1$, Branch 2 deletes $v \in A_1 \subseteq N^+(A_2)$ so $\Pr[v \in Q'] \le \frac{1}{2}(1) + 0 = \frac{1}{2}$ (symmetrically for $A_2$, and $\le 1/2$ outside $A_1 \cup A_2$).
   - $\Pr[x \in N^+[Q']] \ge 1/2$:
     - $x \in A_1$: Branch 1 gives $1$, Branch 2 picks $b \in A_2$ with $b \to x$ giving $\ge \Pr[b \in Q'_2] \ge 1/2$, average $\ge 3/4$.
     - $x \in N^+(A_1) \setminus N^+[A_2]$: pick $a \in A_1$ with $a \to x$ (Branch 1 gives $\ge \Pr[a \in Q'_1] \ge 1/2$) and $x \in V(D_2)$ (Branch 2 gives $\ge 1/2$), average $\ge 1/2$.
     - $x \in N^+(A_1) \cap N^+(A_2)$: both branches give $\ge 1/2$; $x \in V(D_1) \cap V(D_2)$: both branches give $\ge 1/2$. $\blacksquare$

Verified on **60/60** exact `Fraction` lifts (**30 purely oriented 2-in-regular SC** digraphs with zero digons + 30 general $\Delta^- \le 2$ SC digraphs). Combined with Lane 202's Digon+1-Triangle Lift, this closes ~88–90% of random 2-in-regular oriented SC digraphs ($n = 6..9$) and ~85–95% of general $\Delta^- \le 2$ SC digraphs inductively.

---

### New Theorem 2.B (Covered-Source Partial-Drop Digon `JointStrongSim` Lift)

**Theorem 2.B:** Let $a_1 \leftrightarrow a_2$ be a digon in a source-free digraph $D$ such that:
1. $D_1 = D - N^+[a_1]$ is source-free and $N^-(a_1) \setminus N^+[a_1] = \emptyset$ ($a_1$ is never dropped in Branch 1);
2. The source set $S_2$ of $D - N^+[a_2]$ satisfies $S_2 \subseteq N^+(a_1)$ and $D_2 = D - N^+[a_2] - S_2$ is source-free;
3. Either $N^-(a_2) \setminus (N^+[a_2] \cup S_2) = \emptyset$, OR $N^-(a_2) \setminus (N^+[a_2] \cup S_2) = \{u_2\}$ with $S_2$ independent and $N^+(S_2) \cap V(D_2) \subseteq N[u_2] \setminus \{u_2\}$.

Then $\mathrm{JSS}(D_1) \wedge \mathrm{JSS}(D_2) \implies \mathrm{JSS}(D)$.

**Proof:** In Branch 1, output $Q'_1 = Q_1 \cup \{a_1\}$ (every $s \in S_2 \subseteq N^+(a_1)$ is 1-covered with prob $1$ and has $\Pr[s \in Q'_1] = 0$). In Branch 2, output $Q'_2 = Q_2 \cup \{a_2\}$ when $u_2 \notin Q_2$ (then $a_2 \to a_1 \to s$ 2-reaches $S_2$), and $Q'_2 = Q_2 \cup S_2$ when $u_2 \in Q_2$: since $Q_2$ is independent and $u_2 \in Q_2$, $Q_2 \cap (N[u_2] \setminus \{u_2\}) = \emptyset$, so no arc runs from $S_2$ to $Q_2$; and no arc runs from $Q_2$ to $S_2$ since $S_2$ were sources of $D - N^+[a_2]$. Thus $Q'_2 \in \mathcal{Q}(D)$. For $s \in S_2$: $\Pr[s \in Q'] \le \frac{1}{2}(0) + \frac{1}{2}\Pr[u_2 \in Q_2] \le \frac{1}{4} \le \frac{1}{2}$, and $\Pr[s \in N^+[Q']] \ge \frac{1}{2}(1) + \frac{1}{2}(0) = \frac{1}{2}$. All other vertices satisfy the Theorem 2.2 bounds. $\blacksquare$

Verified on **16/16** exact `Fraction` lifts, including the minimal $n=5$ digon escaper `[(0,1),(1,3),(2,0),(2,4),(3,1),(3,4),(4,2)]` (where $2 \leftrightarrow 4$ has $S_2 = \{0\}$).

### Sharp Obstructions in $\Delta^- \le 2$ / 2-In-Regular Oriented SC
- **$d^-(v) = 1$ bypass obstruction:** Deleting $v$ ($N^-(v)=\{u\}$) and adding shortcut arcs $u \to N^+(v) \setminus \{u\}$ preserves $\Delta^- \le 2$ and source-freeness, but stretches 2-paths $u \to w \to z$ into 3-paths $u \to v \to w \to z$ in $D$, breaking QK validity when $u \in Q'$.
- **2-in-regular oriented SC residual (~10%):** Digraphs with no chordless even cycle $(A_1, A_2)$ having $D - N^+[A_i]$ SF and no $d^+(v)=1$ triangle vertex (e.g., $n=6$ escaper `[(0,2),(1,4),(1,5),(2,1),(2,4),(3,0),(3,1),(3,2),(4,3),(4,5),(5,0),(5,3)]`, where $d^+(0)=1$ lies on a 4-cycle rather than a triangle).

---

## Target 3: Unified $z_1$-Closure for $K_2 + K_1$ ($|V \setminus K(D)| \le 3$, $\alpha(D) \le 2$)

### Lemma 3.0 (Exact 4-Line Randomized 0-FP SoS for $\alpha(D) \le 2$)
For any digraph on $P'$ with $\alpha(D[P']) \le 2$ and positive weights $p$ on $P'$, define $Q_x^{\mathrm{rand}}$ for each $x \in P'$ by: if $N_{\mathrm{non}}(x) = \{y \in P' : y \not\sim x\} = \emptyset$, output $\{x\}$; otherwise draw $y \in N_{\mathrm{non}}(x)$ with probability $p(y)/p(N_{\mathrm{non}}(x))$ and output $\{x, y\}$. Because $\alpha \le 2$, $D[N_{\mathrm{non}}(x)]$ is semicomplete, so $\mathbb{E}[p(N^+[Q_x^{\mathrm{rand}}] \cap P')] \ge p(N^+[x] \cap P') + \frac{1}{2} p(N_{\mathrm{non}}(x))$. Weighting by $p(x)$ and summing over $x \in P'$ counts every diagonal $p(x)^2$, every edge $\ge p(x)p(z)$, and every non-edge twice ($\frac{1}{2} + \frac{1}{2} = 1$), yielding $\sum_{x \in P'} p(x) \mathbb{E}[p(N^+[Q_x^{\mathrm{rand}}] \cap P')] \ge \frac{1}{2} p(P')^2$. $\blacksquare$

### New Theorem 3.1++ (Unified $z_1$-Closure — Drops BOTH $N_1 = \emptyset$ and $A_1 \subseteq N^-(0)$)

**Theorem 3.1++:** Let $D$ be a finite loopless source-free digraph with $\alpha(D) \le 2$ and $B = V(D) \setminus K(D) = \{0, 1, 2\}$ inducing $K_2 + K_1$ ($0 \not\sim 1, 2$; $1 \to 2$). Suppose there exists $z_1 \in U(0) \cap U(1)$ with $m(z_1) \le \frac{1}{2} m(M)$ such that for every $x \in A_1 \setminus N^-(0)$ (if any), at least one of $N_0^+(x) = \{y \in N_{\mathrm{non}}(x) \cap P' : 0 \to y, y \not\to 0\}$ or $N_0^-(x) = \{y \in N_{\mathrm{non}}(x) \cap P' : y \to 0\}$ is empty (no condition on $N_1 = K_P \setminus N[z_1]$ at all!). Then JSS cannot fail with Farkas weights $(p, m)$.

**Proof:**
1. Since $1 \to 2$ and $z_1 \in U(0) \cap U(1)$, we have $z_1 \in K(D)$ and $0, 1, 2 \not\to z_1$. Let $A_1 = N^-(z_1) \cap K_P$ and $\tilde{S} = P \setminus N[z_1]$ (semicomplete since $\alpha(D) \le 2$).
2. **Case 1 ($z_1 \to 0$):** Then $\tilde{S} \subseteq P' = P \setminus \{0\}$. For every $s \in \tilde{S}$, $Q_s = \{z_1, s\} \in \mathcal{Q}(D)$ has $m(Q_s) = m(z_1) \le \frac{1}{2} m(M)$ and covers $0$ (via $z_1 \to 0$) and all of $P' \setminus (A_1 \cup \tilde{S})$. Averaging $Q_s$ over $s \in \tilde{S}$ (or using $\{z_1\}$ if $\tilde{S} = \emptyset$) gives
```math
p(0) + p(P') - p(A_1) - \frac{1}{2} p(\tilde{S}) < \frac{1}{2} p(P') + \frac{1}{2} p(0) \implies p(A_1) + \frac{1}{2} p(\tilde{S}) > \frac{1}{2} p(P') + \frac{1}{2} p(0).
```
   Now run randomized 0-FP SoS on $P'$ (Lemma 3.0), replacing:
   - for every $s \in \tilde{S}$: $Q_s^{\mathrm{rand}} \leftarrow \{z_1, s\}$ (contains $s$, covers $0$, and covers $1, 2$ whenever $z_1 \to 1, 2$);
   - for every $x \in A_1 \setminus N^-(0)$: since $z_1 \in U(0)$ and $x \to z_1$, $0 \not\to x$, so $x \not\sim 0$; if $N_0^-(x) = \emptyset$, use $\{x, 0\}$ (covers $0$, $N^+[x]$, and all of $N_0^+(x)$ via $0 \to y$); if $N_0^+(x) = \emptyset$, $Q_x^{\mathrm{rand}}$ uses only $\{x, y\}$ with $y \to 0$ (all covering $0$!).
   - $M$-penalty on $P'$ is $\le \frac{1}{2} m(M)$ by $(1-\alpha)(1-\beta) + \alpha\beta \le 1/2$.
   Every $x \in A_1 \cup \tilde{S}$ now 1-covers $0$ in $P'$-SoS, giving $p(A_1) + p(\tilde{S}) < \frac{1}{2} p(P')$, contradicting $p(A_1) + \frac{1}{2} p(\tilde{S}) > \frac{1}{2} p(P') + \frac{1}{2} p(0)$.
3. **Case 2 ($z_1 \not\sim 0$):** Then $Q_0 = \{z_1, 0\} \in \mathcal{Q}(D)$ covers $0$, $P' \setminus (A_1 \cup \tilde{S})$, and every $s \in \tilde{S} \setminus \{0\}$ with $0 \to s$. Letting $S_0 = \{s \in \tilde{S} \setminus \{0\} : s \to 0, 0 \not\to s\}$, $Q_0$ gives $p(A_1) + p(S_0) > \frac{1}{2} p(P') + \frac{1}{2} p(0)$, while $P'$-SoS (where every $x \in A_1 \cup S_0$ covers $0$) gives $p(A_1) + p(S_0) < \frac{1}{2} p(P')$, contradiction! $\blacksquare$

**Empirical Impact (`verify_all.py` Suite 4):** Across **200** remaining-subcase $K_2 + K_1$ instances, Lane 203's Theorem 3.1 sealed **174/200 (87.0%)**, whereas **New Theorem 3.1++ seals 200/200 (100.0%)** (with exact `Fraction` JSS $\min t^* = 1/2$).

**Exact Residual Frontier of $|V \setminus K(D)| \le 3$ ($\alpha \le 2$):** Only (i) the singleton-heavy-overlap case $U(0) \cap U(1) = \{v^*\}$ ($m(v^*) > \frac{1}{2} m(M)$) with $1 \to z_2$ (or $U(0) \cap U(2) = \{v^*\}$), and (ii) the unobserved (0/200) micro-case where $x \in A_1 \setminus N^-(0)$ has $0 < p(N_0^+(x)) < 2 p(N_0^-(x))$.
