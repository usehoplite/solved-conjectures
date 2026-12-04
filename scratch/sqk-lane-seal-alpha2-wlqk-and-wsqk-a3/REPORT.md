# SQK Lane 163 Report: Audit of Lane 161, $\alpha(D) \le 2$ WLQK, and WSQK / 2-Disjoint-QKs

**Working directory:** `scratch/sqk-lane-seal-alpha2-wlqk-and-wsqk-a3/`
**Exact SQK target:** Every finite loopless source-free digraph $D = (V, A)$ has an independent set $Q \subseteq V$ reaching every vertex in at most two outward arcs ($R_2(Q) = V$) with $2|Q| \le |V|$.
**Verifier:** `python3 scratch/sqk-lane-seal-alpha2-wlqk-and-wsqk-a3/verify_all.py` (exact integer / `fractions.Fraction` checks; exits `0`).

---

## Executive Summary

| Target / Claim | Classification | Verdict & Exact Status |
| :--- | :--- | :--- |
| **Lane 161 W1** (Sink-Pendant Equivalence & $P_7^+$ $\gamma = 3/7$) | **Proved** | Verified mathematically (works with digons, sinks, zero weights); exact primal/dual certificate $\gamma(P_7^+) = 3/7$ checked in `verify_all.py`. |
| **Lane 161 W2** (2-Disjoint-QKs for all $\alpha(D) \le 2$) | **Proved** | Verified mathematically via Universal Single-Vertex Avoidance + triangle-free intersecting-edge argument; checked on 523 avoidance + 100 $\alpha \le 2$ samples. |
| **Lane 161 W3** (Stated $U_{\text{safe}}$-2-Reach Light-IS lifting) | **Refuted (Counterexample)** | **Catch:** 6-vertex source-free counterexample $W_{6,\mathrm{W3}}$ breaks the stated lifting claim ($Q'' \cup (S \setminus N^+(Q''))$ misses $c \in C$; patching with $c$ violates $w(Q) \le W/2$). |
| **Repaired Theorem W3** (Locked-2-Reach Light-IS) | **Proved** | Repaired by restricting $C \subseteq N^+(N^+(S_{\text{locked}})) \setminus N^+[S]$ where $S_{\text{locked}} = \{s \in S : N^-(s) \cap V(D'') = \emptyset\}$. Checked on 198 plain + 388 locked-$C$ samples. |
| **Lane 161 Thm 3.1** ($\Phi_{\mathrm{QK}}$ Closure & Global Defect Identity) | **Proved** | Verified algebraically; 400/400 exact rational identity + closure checks pass. |
| **Lane 161 Thm 3.2** ($B(I^*)$ Structural In-Domination) | **Proved (with tie-break)** | Verified mathematically; requires lexicographic choice of $u^* \in M(v^*)$ maximizing $(w(N^+[u] \cap M(v^*)), \lvert N^+[u] \cap M(v^*) \rvert)$ so $u^*$ is always a 2-king of $D[M(v^*)]$ even with zero weights. |
| **Heavy-IS $\implies \max_{v \in V_{\mathrm{QK}}} \Phi_{\mathrm{QK}}(v) \ge W/2$ ($\alpha \le 2$)** | **Refuted (Counterexamples)** | Exact strongly connected oriented $\alpha = 2$ witnesses: $W_{7,\mathrm{HIS},\Phi_{\mathrm{QK}}}$ ($n=7$, margin $17$, $\max \Phi_{\mathrm{QK}}/W = 197/406 < 1/2$) and $W_{9,\mathrm{HIS},S_{\mathrm{ok}}=\emptyset}$ ($n=9$, $S_{\mathrm{ok}} = \emptyset$, margin $1$, $\max \Phi_{\mathrm{QK}}/W = 479/1001 < 1/2$). |
| **New Theorem 2.A** (Unconditional 2-IS $B(I^*)$-Closure) | **Proved** | For any $\alpha(D) \le 2$ digraph and $w \ge 0$ ($W > 0$), any 2-vertex QK $\{b_1, b_2\}$ of $D[B(I^*)]$ is a QK of $D$ with $N^+[I^*] \subseteq N^+(\{b_1, b_2\})$ and $w(N^+[\{b_1, b_2\}]) > W/2$. |
| **New Theorem 3.A** ($\Delta^-(D) \le 1$ and $\Delta^+(D) \le 1$ 2-Disjoint-QKs) | **Proved** | Constructive linear-time proof of two disjoint QKs (hence WSQK) for all finite loopless source-free digraphs with $\Delta^-(D) \le 1$ or $\Delta^+(D) \le 1$. |
| **Proposition 3.B** ($P_7^+$ Fano Collinearity Obstruction) | **Proved** | Every unordered sink pair of $P_7^+$ lies in a unique minimal QK $Q_x$, forcing $\alpha(P_7^+) = 7$ and 0 disjoint QK pairs among all 56 QKs. |
| **Strict 3-Reduction $\Phi_{\mathrm{QK}}$ / $B(I^*)$-heavy-QK / $\alpha \le 3$ & $\Delta \le 2, 3$ 2-OKP** | **Empirical Search Only** | Bounded C++ SA/probe searches found 0 counterexamples in tested ranges; no universal theorem is claimed. |

---

## Target 1: Independent Audit of Lane 161 (`sc_9be2ab8878dc20da85db76e95466dc2ce11e2c7beef34e6832cc8a71335d64b9`)

### 1.1 Theorem W1 (Sink-Pendant Equivalence) — **VERIFIED**

**Statement.** Given a finite loopless source-free digraph $D_0 = (V_0, A_0)$, form its sink-pendant extension $D_0^+$ on $V_0 \sqcup V_0'$ ($V_0' = \{v' : v \in V_0\}$) by adding one arc $v \to v'$ for each $v \in V_0$. For any nonnegative weights $w(v) = a_v$, $w(v') = b_v$,
$$\min_{Q^+ \in \mathrm{QK}(D_0^+)} w(Q^+) = \min_{Q \in \mathrm{QK}(D_0)} \Bigl(\sum_{v \in Q} a_v + \sum_{v \in V_0 \setminus N^+_{D_0}[Q]} b_v\Bigr).$$

**Proof check.**
- Every $v' \in V_0'$ is a sink with unique in-neighbor $v \in V_0$.
- If $Q^+ \in \mathrm{QK}(D_0^+)$, let $Q = Q^+ \cap V_0$. Since sinks have out-degree $0$, they cannot help 2-reach any vertex in $V_0$, so $Q \in \mathrm{QK}(D_0)$. For each $v \in V_0$, $v'$ is 2-reached by $Q$ iff $v \in N^+_{D_0}[Q]$. Thus every $v \notin N^+_{D_0}[Q]$ must have $v' \in Q^+$. Conversely, $Q_{\min}(Q) := Q \cup \{v' : v \in V_0 \setminus N^+_{D_0}[Q]\}$ is independent (no arcs leave $V_0'$, and $v \in Q \implies v \in N^+_{D_0}[Q] \implies v' \notin Q_{\min}(Q)$) and 2-reaches all of $V_0 \sqcup V_0'$.
- Because $w \ge 0$, removing optional sinks from $Q^+ \supseteq Q_{\min}(Q)$ never increases $w(Q^+)$. The proof holds verbatim with digons, sinks in $D_0$, and zero weights.
- **Exact $P_7^+$ certificate:** For the Paley tournament $P_7$ on $\mathbb{Z}_7$ (arcs $i \to i + \{1,2,4\}$), $P_7^+$ has 7 minimal QKs $Q_x = \{x\} \cup \{k+7 : k \in N^-_{P_7}(x)\}$ and $7 \cdot 2^3 = 56$ total QKs, with 0 disjoint pairs. Uniform $\mu$ over the 7 minimal QKs gives $\max_v \Pr[v \in Q] = 3/7$; dual weights $w(0..6) = 0, w(7..13) = 1/7$ give $\min_{Q \in \mathrm{QK}(P_7^+)} w(Q) = 3/7$, certifying $\gamma(P_7^+) = 3/7 < 1/2$.

### 1.2 Theorem W2 (2-Disjoint-QKs for $\alpha(D) \le 2$) — **VERIFIED**

**Lemma (Universal Single-Vertex Avoidance).** In any finite loopless source-free digraph $D$ and for any $v \in V(D)$, there exists $Q \in \mathrm{QK}(D)$ with $v \notin Q$.

*Proof.* Since $D$ is source-free, $A = N^-(v) \ne \emptyset$. Let $Q_0$ be a Chvátal–Lovász quasi-kernel of $D[A]$ (nonempty since $A \ne \emptyset$). Then $v \in N^+(Q_0) \subseteq N^+[Q_0]$. Let $R = V \setminus N^+[Q_0]$ and let $Q_1$ be a quasi-kernel of $D[R]$. Set $Q = Q_1 \cup (Q_0 \setminus N^+(Q_1))$.
- $v \notin Q$ since $v \in N^+(Q_0) \setminus Q_0$ and $v \notin R$.
- $Q$ is independent: $Q_0, Q_1$ are independent, no arcs go from $Q_0$ to $R \supseteq Q_1$, and no arcs go from $Q_1$ to $Q_0 \setminus N^+(Q_1)$.
- $Q$ 2-reaches $V$: $Q_1$ 2-reaches $R$; every $u \in Q_0 \cap N^+(Q_1)$ is 1-reached by $Q_1$, so every $x \in N^+(u)$ is 2-reached by $Q_1$; every remaining vertex of $N^+[Q_0]$ is in $N^+[Q_0 \setminus N^+(Q_1)]$. $\square$

**Proof of W2.** Let $\alpha(D) \le 2$ and suppose $D$ has no two disjoint QKs. Every QK has size $1$ or $2$. If $D$ had a 1-QK $\{v\}$, Single-Vertex Avoidance gives a QK $Q$ with $v \notin Q$, so $\{v\}$ and $Q$ are disjoint — contradiction. Thus every QK has size $2$, and the QKs form an intersecting 2-uniform hypergraph (graph $H$ on $V$). Since any two edges of $H$ intersect, $H$ is either a star (all QKs share a common vertex $v$, impossible by Single-Vertex Avoidance) or a triangle $K_3$ on $\{a, b, c\}$. But $K_3$ in $H$ means $\{a,b\}, \{b,c\}, \{c,a\}$ are all independent sets in $D$, making $\{a,b,c\}$ an independent set of size $3$, contradicting $\alpha(D) \le 2$. $\square$

### 1.3 Theorem W3 — **CRITICAL CATCH & REPAIRED THEOREM**

**Lane 161's stated claim (Refuted).** Given an independent set $S$, let $U_{\mathrm{safe}} = \{u \in N^+(S) : N^-(u) \subseteq N^+[S]\}$ and $C \subseteq N^+(U_{\mathrm{safe}}) \setminus N^+[S]$. If $D'' = D - (N^+[S] \cup C)$ is source-free and $w(S) \le w(N^+(S)) + w(C)$, then any WSQK $Q''$ of $D''$ lifts to a WSQK $Q = Q'' \cup (S \setminus N^+(Q''))$ of $D$.

**Explicit Counterexample $W_{6,\mathrm{W3}}$ ($n = 6$, source-free).**
- Vertices $\{0,1,2,3,4,5\}$, arcs:
  $$A = \{(0,1), (1,2), (2,4), (3,4), (4,5), (5,3), (3,0)\}.$$
- Take $S = \{0\}$. Then $N^+(S) = \{1\}$, $N^-(1) = \{0\} \subseteq N^+[S] = \{0,1\}$, so $U_{\mathrm{safe}} = \{1\}$.
- Take $C = \{2\} \subseteq N^+(U_{\mathrm{safe}}) \setminus N^+[S]$.
- Then $D'' = D[\{3,4,5\}]$ is the directed 3-cycle $3 \to 4 \to 5 \to 3$, which is source-free.
- Weights $w = [1, 0, 10, 1, 1, 1]$ ($W = 14$): $w(S) = 1 \le 0 + 10 = w(N^+(S)) + w(C)$.
- $Q'' = \{3\}$ is a valid WSQK of $D''$ with $w(Q'') = 1 \le 3/2 = w(V(D''))/2$.
- **Failure:** Because $3 \to 0$, $S \setminus N^+(Q'') = \emptyset$, so the proposed lift is $Q = \{3\}$. Its 2-reach is $\{3, 4, 0, 5, 1\}$, which **misses vertex $2 \in C$** (at distance 3: $3 \to 0 \to 1 \to 2$). Patching by adding vertex $2$ gives $Q \cup \{2\} = \{2, 3\}$ of weight $11 > 7 = W/2$, violating the half-weight bound.

**Repaired Theorem W3 (Locked-2-Reach Light-IS).**
Let $S \subseteq V$ be an independent set and $C \subseteq V \setminus N^+[S]$ be a set such that:
1. $D'' = D - (N^+[S] \cup C)$ is source-free (or empty);
2. Defining $S_{\mathrm{locked}} := \{s \in S : N^-(s) \cap V(D'') = \emptyset\}$, we have $C \subseteq N^+(N^+(S_{\mathrm{locked}})) \setminus N^+[S]$;
3. $w(S) \le w(N^+(S)) + w(C)$.

Then if $D''$ admits a WSQK $Q''$ with $w(Q'') \le \frac{1}{2} w(V(D''))$ (taking $Q'' = \emptyset$ when $V(D'') = \emptyset$), the lifted set $Q := Q'' \cup (S \setminus N^+(Q''))$ is a WSQK of $D$ with $w(Q) \le W/2$.

*Proof.*
- **Independence:** $Q''$ and $S$ are independent; no arcs go from $S$ to $V(D'') \supseteq Q''$ (as $N^+(S)$ was deleted); no arcs go from $Q''$ to $S \setminus N^+(Q'')$ by definition.
- **2-reachability:** $Q''$ 2-reaches $V(D'')$. Every $s \in S \cap N^+(Q'')$ is 1-reached by $Q''$, so all of $N^+(s)$ is 2-reached by $Q''$. Every $s \in S \setminus N^+(Q'')$ is in $Q$, so $N^+[s]$ is 1-reached by $Q$. Finally, every $s \in S_{\mathrm{locked}}$ has $N^-(s) \cap V(D'') = \emptyset$, hence $s \notin N^+(Q'')$, so $S_{\mathrm{locked}} \subseteq Q$; therefore every $c \in C \subseteq N^+(N^+(S_{\mathrm{locked}}))$ is 2-reached by $Q$.
- **Weight:** $w(Q) \le w(Q'') + w(S) \le \frac{1}{2} w(V(D'')) + \frac{1}{2}(w(S) + w(N^+(S)) + w(C)) = W/2$, since $w(S) \le w(N^+(S)) + w(C)$ implies $2w(S) \le w(S) + w(N^+(S)) + w(C)$. $\square$

*(Remark: Setting $C = \emptyset$ recovers plain Light-IS unconditionally.)*

### 1.4 Theorems 3.1 & 3.2 — **VERIFIED**

- **Theorem 3.1 ($\Phi_{\mathrm{QK}}$ Closure & Global Defect Identity):**
  For $\alpha(D) \le 2$, let $M_{\mathrm{QK}}(v) = \{u \in V : \{u, v\} \in \mathrm{QK}(D)\}$ and $\Phi_{\mathrm{QK}}(v) = w(N^+[v]) + \frac{1}{2} w(M_{\mathrm{QK}}(v))$.
  1. *Closure:* If $v \in V_{\mathrm{QK}}$ and $\Phi_{\mathrm{QK}}(v) \ge W/2$, then either $\{v\} \in \mathrm{QK}(D)$ (with $w(N^+[v]) = \Phi_{\mathrm{QK}}(v) \ge W/2$ if $M_{\mathrm{QK}}(v) = \emptyset$, or $M_{\mathrm{QK}}(v)$ nonempty), or $M_{\mathrm{QK}}(v) \ne \emptyset$. Since $M_{\mathrm{QK}}(v) \subseteq M(v)$ is semicomplete (as $\alpha(D) \le 2$), picking $u^* \in M_{\mathrm{QK}}(v)$ maximizing $w(N^+[u^*] \cap M_{\mathrm{QK}}(v))$ gives $w(N^+[u^*] \cap M_{\mathrm{QK}}(v)) \ge \frac{1}{2} w(M_{\mathrm{QK}}(v))$, so $\{v, u^*\} \in \mathrm{QK}(D)$ has $w(N^+[\{v, u^*\}]) \ge w(N^+[v]) + \frac{1}{2} w(M_{\mathrm{QK}}(v)) = \Phi_{\mathrm{QK}}(v) \ge W/2$.
  2. *Global Defect Identity:* Summing $w(v)\Phi_{\mathrm{QK}}(v)$ over $v \in V$ counts each diagonal term $w(v)^2$, each single arc once, each digon twice, each QK non-edge twice with factor $1/2$ (total $1$), and each non-QK non-edge $0$ times:
     $$\sum_{v \in V} w(v)\Phi_{\mathrm{QK}}(v) = \frac{W^2 + \sum_{v \in V} w(v)^2}{2} + \sum_{\{u,v\} \text{ digon}} w(u)w(v) - \sum_{\substack{\{u,v\} \text{ non-edge} \\ \{u,v\} \notin \mathrm{QK}(D)}} w(u)w(v).$$
- **Theorem 3.2 ($B(I^*)$ Structural In-Domination):**
  Let $v^* \in \arg\max_{v \in V} \Phi(v)$ where $\Phi(v) = w(N^+[v]) + \frac{1}{2} w(M(v))$; by the same averaging identity (with no non-QK defect), $\Phi(v^*) > W/2$ whenever $W > 0$. If $M(v^*) \ne \emptyset$, $D[M(v^*)]$ is semicomplete; choose $u^* \in M(v^*)$ maximizing the pair $(w(N^+[u] \cap M(v^*)), |N^+[u] \cap M(v^*)|)$ lexicographically.
  - Then $w(N^+[I^*]) \ge \Phi(v^*) > W/2$ for $I^* = \{v^*, u^*\}$, AND $u^*$ is a 2-king of $D[M(v^*)]$ (if $b \in M(v^*) \setminus R_2^{M(v^*)}(u^*)$, then $b \to N^+[u^*] \cap M(v^*)$, strictly increasing cardinality without decreasing weight).
  - Hence $B(I^*) := V \setminus R_2(I^*)$ is disjoint from $N^+[v^*] \cup M(v^*)$, forcing $b \to v^*$ and $v^* \not\to b$ for every $b \in B(I^*)$. Consequently $N^+[v^*] \subseteq R_2(b)$, $N^-(b) \cap N^+[I^*] = \emptyset$, and $w(N^-_{\mathrm{only}}(b)) \le W - w(N^+[I^*]) \le W - \Phi(v^*) < W/2$.

---

## Target 2: $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$

### 2.1 Exact Counterexamples to Heavy-IS $\implies \max_{v \in V_{\mathrm{QK}}} \Phi_{\mathrm{QK}}(v) \ge W/2$

Heavy-IS alone ($w(N^+(S)) > w(S)$ for every nonempty independent set $S$) does **not** force $\max_{v \in V_{\mathrm{QK}}} \Phi_{\mathrm{QK}}(v) \ge W/2$, even on strongly connected oriented $\alpha(D) = 2$ digraphs with $S_{\mathrm{ok}} = \emptyset$ (no 1-QKs).

| Witness | $n$ | $\lvert A \rvert$ | SC / Ori / $\alpha$ | $\#\text{1-QKs}$ | Integer weights $w$ ($W$) | Min Heavy-IS margin | $\max_{v \in V_{\mathrm{QK}}} \Phi_{\mathrm{QK}}(v)/W$ | $\max_{Q \in \mathrm{QK}} w(N^+[Q])/W$ | Safe-Out / Locked reductions |
| :--- | :---: | :---: | :---: | :---: | :--- | :---: | :---: | :---: | :---: |
| $W_{7,\mathrm{HIS},\Phi_{\mathrm{QK}}}$ | 7 | 15 | Yes / Yes / 2 | 1 | `[1, 40, 40, 1, 64, 25, 32]` ($203$) | $17 > 0$ | $197/406 \approx 0.48522 < 1/2$ | $178/203 \approx 0.87685$ | 7 / 5 applicable |
| $W_{9,\mathrm{HIS},S_{\mathrm{ok}}=\emptyset}$ | 9 | 25 | Yes / Yes / 2 | 0 | `[5, 141, 18, 217, 3, 2, 102, 223, 290]` ($1001$) | $1 > 0$ | $479/1001 \approx 0.47852 < 1/2$ | $71/91 \approx 0.78022$ | 9 / 6 applicable |

- **$W_{7,\mathrm{HIS},\Phi_{\mathrm{QK}}}$ arcs:** `(0,1),(0,2),(1,5),(1,6),(2,1),(2,6),(3,4),(4,1),(4,2),(4,5),(5,0),(5,2),(5,6),(6,3),(6,4)`.
- **$W_{9,\mathrm{HIS},S_{\mathrm{ok}}=\emptyset}$ arcs:** `(0,2),(0,5),(0,8),(1,3),(1,5),(1,8),(2,4),(2,5),(2,8),(3,0),(3,7),(4,1),(4,7),(5,4),(6,1),(6,3),(6,4),(6,5),(7,1),(7,5),(7,6),(8,3),(8,4),(8,5),(8,7)`.

Both witnesses are verified with exact `fractions.Fraction` arithmetic in `verify_all.py`. Note that **neither witness survives Safe-Out-Heavy-IS or Locked-2-Reach**.

### 2.2 New Theorem 2.A (Unconditional 2-IS $B(I^*)$-Closure) — **PROVED**

**Theorem 2.A.** Let $D = (V, A)$ be any finite loopless digraph with $\alpha(D) \le 2$ and vertex weights $w : V \to \mathbb{R}_{\ge 0}$ with $W = \sum_{v \in V} w(v) > 0$. Let $I^* = \{v^*, u^*\}$ be the Theorem 3.2 independent pair (assuming $M(v^*) \ne \emptyset$), and let $B = B(I^*) = V \setminus R_2(I^*)$. If $D[B]$ admits a 2-vertex quasi-kernel $\{b_1, b_2\}$, then:
1. $N^+[I^*] \subseteq N^+(\{b_1, b_2\})$;
2. $\{b_1, b_2\} \in \mathrm{QK}(D)$;
3. $w(N^+[\{b_1, b_2\}]) \ge w(b_1) + w(b_2) + w(N^+[I^*]) \ge w(b_1) + w(b_2) + \Phi(v^*) > W/2$.

*Proof.*
1. Take any $x \in N^+[I^*]$. Since $B = V \setminus R_2(I^*)$ is disjoint from $N^+[I^*]$, $x \notin \{b_1, b_2\}$. Furthermore, neither $x \to b_1$ nor $x \to b_2$ can hold, because $x \in N^+[I^*]$ and $x \to b_i$ would place $b_i \in R_2(I^*)$, contradicting $b_i \in B$. Since $\{b_1, b_2\}$ is an independent set of size $2$ and $\alpha(D) \le 2$, $\{x, b_1, b_2\}$ cannot be independent; hence $b_1 \to x$ or $b_2 \to x$. Thus $N^+[I^*] \subseteq N^+(\{b_1, b_2\})$.
2. Every $b \in B$ is 2-reached by $\{b_1, b_2\}$ inside $D[B]$. Every $x \in N^+[I^*]$ is 1-reached by $\{b_1, b_2\}$ by (1). Every $y \in R_2(I^*) \setminus N^+[I^*]$ has an in-neighbor $x \in N^+[I^*]$, hence is 2-reached by $\{b_1, b_2\}$. Since $\{b_1, b_2\}$ is independent, $\{b_1, b_2\} \in \mathrm{QK}(D)$.
3. Since $\{b_1, b_2\} \cap N^+[I^*] = \emptyset$ and $N^+[I^*] \subseteq N^+(\{b_1, b_2\})$,
   $$w(N^+[\{b_1, b_2\}]) \ge w(b_1) + w(b_2) + w(N^+[I^*]) \ge w(b_1) + w(b_2) + \Phi(v^*) > W/2. \quad \square$$

**Immediate Corollary.** In any hypothetical counterexample to $\alpha(D) \le 2$ WLQK $\ge 1/2$, $B(I^*)$ is nonempty and **every quasi-kernel of $D[B(I^*)]$ must have size $1$** (no 2-vertex QK of $D[B(I^*)]$ can exist). Theorem 2.A is unconditional (requires no Heavy-IS, works with digons, sinks, and zero weights).

### 2.3 Bounded Empirical Searches on Target 2 (Not Proofs)

| Probe (`timeout 30s`) | Scope | Instances Surviving / Tested | Observed Minimum | Notes |
| :--- | :--- | :---: | :---: | :--- |
| `sa_target2_strict.cpp` | $\alpha \le 2$, SC, strict survival of Heavy-IS + Safe-Out-Heavy-IS + Locked-2-Reach ($n=7..12$ ori, $n=8,10$ dig) | 7,263 surviving | $\min \Phi_{\mathrm{QK}}(V_{\mathrm{QK}})/W = 0.54545$ | 0 surviving instances with $S_{\mathrm{ok}} = \emptyset$ |
| `probe_bi_opt_and_t3_deg.cpp` (Part 1) | $\alpha \le 2$, SC, Heavy-IS, $B(I^*) \ne \emptyset$ ($n=7..11$) | 1,353 | $\min B(I^*)\text{-heavy-QK}/W = 0.62478$ | Empirical only |
| `probe_bi_and_min_alpha.cpp` (Part 1) | $\alpha \le 2$, SC, Heavy-IS, $B(I^*) \ne \emptyset$ ($n=7..11$) | 593 | $\min B(I^*)\text{-heavy-QK}/W = 0.65701$ | Empirical only |

---

## Target 3: WSQK and 2-Disjoint-QKs Beyond $\alpha(D) \le 2$

### 3.1 New Theorem 3.A (Constructive 2-Disjoint-QKs for $\Delta^-(D) \le 1$ and $\Delta^+(D) \le 1$) — **PROVED**

**Theorem 3.A.** Every finite loopless source-free digraph $D = (V, A)$ with $\Delta^-(D) \le 1$ (or $\Delta^+(D) \le 1$) admits two vertex-disjoint quasi-kernels $Q_1, Q_2 \in \mathrm{QK}(D)$ (and therefore satisfies WSQK: $\min_{Q \in \mathrm{QK}(D)} w(Q) \le W/2$ for all $w \ge 0$).

*Proof.*
- **Case 1: $\Delta^-(D) \le 1$.** Since $D$ is source-free, every vertex $v$ has a unique in-neighbor $p(v) \ne v$. Thus each weak component of $D$ is a functional digraph consisting of a single directed cycle $C = (c_0 \to c_1 \to \dots \to c_{k-1} \to c_0)$ ($k \ge 2$) with rooted out-trees hanging off the cycle vertices. We construct disjoint $Q_1, Q_2$ together with their exact distances $(d_1(v), d_2(v)) \in \{0, 1, 2\}^2 \setminus \{(2, 2)\}$ on each component:
  1. *On the cycle $C$:*
     - If $k$ is even: set $Q_1 \cap C = \{c_0, c_2, \dots, c_{k-2}\}$ and $Q_2 \cap C = \{c_1, c_3, \dots, c_{k-1}\}$, giving $(d_1, d_2) \in \{(0,1), (1,0)\}$.
     - If $k \ge 3$ is odd: set $Q_1 \cap C = \{c_0, c_2, \dots, c_{k-3}\}$ and $Q_2 \cap C = \{c_1, c_3, \dots, c_{k-2}\}$. Both sets are disjoint and independent on $C$. The unique vertex at distance $2$ from $Q_1$ is $c_{k-1}$ (which has $d_2(c_{k-1}) = 1$), and the unique vertex at distance $2$ from $Q_2$ is $c_0$ (which has $d_1(c_0) = 0$). Hence $(d_1(v), d_2(v)) \ne (2, 2)$ for all $v \in C$.
  2. *Down each out-tree (BFS order from $C$):* For any non-cycle vertex $x$ with unique parent $u = p(x)$ already assigned $(a, b) = (d_1(u), d_2(u)) \in \{0, 1, 2\}^2 \setminus \{(2, 2)\}$:
     - If $a = 2$ (so $b \le 1$): place $x \in Q_1$, giving $(d_1(x), d_2(x)) = (0, b+1) \ne (2,2)$.
     - Else if $b = 2$ (so $a \le 1$): place $x \in Q_2$, giving $(d_1(x), d_2(x)) = (a+1, 0) \ne (2,2)$.
     - Else if $(a, b) = (1, 1)$: place $x \in Q_1$, giving $(d_1(x), d_2(x)) = (0, 2) \ne (2,2)$.
     - Else ($a = 0$ or $b = 0$, and $a, b \le 1$): place $x \notin Q_1 \cup Q_2$, giving $(d_1(x), d_2(x)) = (a+1, b+1) \ne (2,2)$.
     In every branch, $x$ is placed in $Q_i$ only when $d_i(u) \ge 1$ (so $u \notin Q_i$, preserving independence since $u$ is $x$'s unique in-neighbor), $x$ is never placed in both $Q_1$ and $Q_2$, and $(d_1(x), d_2(x)) \in \{0,1,2\}^2 \setminus \{(2,2)\}$.
- **Case 2: $\Delta^+(D) \le 1$.** Since $D$ is source-free, $n \le \sum_{v \in V} d^-(v) = |A| = \sum_{v \in V} d^+(v) \le n$, forcing $d^-(v) = d^+(v) = 1$ for every $v \in V$. Hence $\Delta^-(D) = 1$, reducing immediately to Case 1 (a disjoint union of directed cycles). $\square$

### 3.2 Proposition 3.B ($P_7^+$ Fano Collinearity Obstruction) — **PROVED**

**Proposition 3.B.** In $P_7^+$ ($n = 14$, $\alpha = 7$), the 7 minimal quasi-kernels $Q_x = \{x\} \cup \{k+7 : k \in N^-_{P_7}(x)\}$ ($x \in \mathbb{Z}_7$) form the lines of the Fano plane $\mathrm{PG}(2, 2)$ on the 7 sinks $\{7, \dots, 13\}$: every unordered pair of sinks $\{i+7, j+7\}$ ($i \ne j$) lies in a **unique** minimal QK $Q_x$.

*Proof.* $N^-_{P_7}(x) = \{x - 1, x - 2, x - 4\} \pmod 7$ is a $(7, 3, 1)$ cyclic difference set in $\mathbb{Z}_7$ (every nonzero residue mod 7 has a unique representation as $a - b$ with $a, b \in \{1, 2, 4\}$). Thus every pair of sinks lies in a unique $Q_x$, and any two distinct minimal QKs intersect in a unique sink. Because every QK of $P_7^+$ contains some $Q_x$, all 56 QKs are pairwise intersecting. $\square$

### 3.3 Bounded Empirical Searches on Target 3 (Not Proofs)

| Probe (`timeout 30s`) | Class Searched | Parameter Range | 2-OKP-Free Hits | Notes |
| :--- | :--- | :--- | :---: | :--- |
| `sa_target3_a3_and_d3.cpp` | $\alpha \le 3, 4, 5$ (ori & dig, with/without sinks) | $n \in \{6..14\}$ | 0 | $\min \text{disj} = 1$ on $\alpha \le 3$ |
| `probe_t3_octa.cpp` | $\alpha \le 3$ octahedron-seeded SA | $n \in \{6..12\}$ | 0 | $\min \text{disj} = 1$ |
| `probe_bi_opt_and_t3_deg.cpp` (Part 2) | $\Delta^- \le 2$, $\Delta^+ \le 2$, $\Delta^+ \le 3$ | $n \in \{8..14\}$ | 0 | $\min \text{disj} \ge 1$ |
| `probe_bi_and_min_alpha.cpp` (Part 2) | $\alpha \le 3$: can a 2-QK hit all QKs? | $n \in \{6..11\}$, 36,000 samples | 0 | Empirical only |

---

## Reproducibility & Verification Receipt

All exact claims, counterexamples, and constructive algorithms are verified with exact integer / `fractions.Fraction` arithmetic by:

```bash
python3 scratch/sqk-lane-seal-alpha2-wlqk-and-wsqk-a3/verify_all.py
```

Observed output (exit code `0`):
- **Suite 1:** W1 (`C3`, `C5`, `P7`, `Digon+Sink`; $P_7^+$ primal=dual $\gamma = 3/7$); W2 (523 single-vertex avoidance + 100 $\alpha \le 2$ checks); W3 catch (`W6_W3`) + Repaired W3 (198 plain + 388 locked-$C$ checks); Thm 3.1 (400/400 sampled exact checks) & Thm 3.2 (5 sampled $B(I^*)$ checks).
- **Suite 2:** Exact witnesses $W_{7,\mathrm{HIS},\Phi_{\mathrm{QK}}}$ ($197/406 < 1/2$, margin $17$) and $W_{9,\mathrm{HIS},S_{\mathrm{ok}}=\emptyset}$ ($479/1001 < 1/2$, margin $1$); New Theorem 2.A (25 exact witness checks, 0 failures).
- **Suite 3:** New Theorem 3.A (150/150 $\Delta^- \le 1$ + 30/30 $\Delta^+ \le 1$ constructive 2-disjoint-QKs); Proposition 3.B ($P_7^+$ Fano collinearity).
