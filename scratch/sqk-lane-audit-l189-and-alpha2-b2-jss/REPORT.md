# SQK Lane 193: Independent Audit of Lane 189, Complete Zero-Induction Closure of $|B| \le 2$ & Semicomplete $|B| \le 3$ ($\alpha(D) \le 2$), and Augmented Source-Peeling (`C-Swap-W` & `C-DigonW`)

## Executive Summary

| Target / Result | Verdict / Status | Exact Scope & Key Evidence |
|---|---|---|
| **1.1 Lane 189 Thm 2.1 & Cor 2.2** (Weight-Shifting Closure for Semicomplete-$B$) | **Thm 2.1 AIRTIGHT; Cor 2.2 PRECISION CATCH & ZERO-INDUCTION UPGRADE** | Thm 2.1 holds for universal minimal CEs (or GID-free digraphs), including the $w(K_P) = 0$ edge case. **Catch:** Cor 2.2's GID-deletion reduction $D \mapsto D - u$ is **non-hereditary** for $\delta^- \ge 2$, $|B| \le 2$, and semicomplete-$B$ (explicit witness `W8_cor22_nonhered`, $n=8$: $|B(D)|=2$ semicomplete, $\delta^-(D)=2$, $u=0$ has $V\setminus N[0]=\emptyset$, yet $\delta^-(D-0)=1$ and $|B(D-0)|=3$ is non-semicomplete). **Repair & Upgrade (New Lemma 1.1 + Thm 1.2):** Zero-Induction GID Weight-Transfer eliminates GID deletion completely and upgrades Cor 2.2 to a **zero-induction** theorem for **arbitrary $\delta^-(D) \ge 1$**. |
| **1.2 Lane 189 Thm 2.3** (Non-Adjacent $|B|=2$, $U(u_1)\cap U(u_2)=\emptyset$) | **100% AIRTIGHT** | Zero-induction closure for all source-free $\alpha(D)\le 2$ (arbitrary $\delta^-\ge 1$, arbitrary digons/sinks); constructively verified on 30 instances in exact `Fraction`. |
| **1.3 Lane 189 Thm C-Swap** | **100% AIRTIGHT** | Independence, 2-reachability, $\Pr[v\in Q]\le 1/2$, $\Pr[v\in N^+[Q]]\ge 1/2$ hold for all $v\in V(D)$ and arbitrary digons; constructively verified on 30 digraphs (15 escapers, 30 digons) in exact `Fraction`. |
| **2.1 NEW THEOREM 2.1 (100% $|V\setminus K(D)| \le 2$ Closure, $\alpha(D) \le 2$)** | **PROVED (ZERO INDUCTION, ALL $\delta^-\ge 1$)** | Seals the last remaining $|B|=2$ subcase (non-adjacent $B=\{u_1,u_2\}$ with $Z=U(u_1)\cap U(u_2)\ne\emptyset$) via **Zero-Induction GID Weight-Transfer + Sum-of-Squares Averaging** ($\frac{1}{2}(w'(u_1)-w'(u_2))^2 + \frac{1}{2}\sum_{x\in P_K} w'(x)^2 < 0$). Combined with Thms A1, 1.2, and 2.3, this seals **100% of $|V\setminus K(D)| \le 2$** for all source-free $\alpha(D)\le 2$ digraphs. Verified in exact `Fraction` on **1,000 / 1,000** non-adj $|B|=2, Z\ne\emptyset$ instances (plus exact kings-only failure witness $t_{\mathrm{kings}} = 2/5 < 1/2$, $t_{\mathrm{full}} = 5/8$). |
| **2.2 NEW THEOREM 2.2 (Semicomplete $|B| \le 3$ One-Way $C_3$ Closure) & Sharp $|B\cap P|=4$ Obstruction** | **PROVED FOR $|B|\le 3$; SHARP ALGEBRAIC BARRIER AT $|B\cap P|=4$** | **New Thm 2.2** seals **100% of semicomplete $|B| \le 3$** (including one-way $C_3$) with **zero induction, arbitrary $\delta^-\ge 1$, arbitrary digons/sinks** via coupled $D[K_P], D[S], D[S_0]$ averaging. Witness `W10_C3_all_vstar` ($n=10$, SC, $\delta^-\ge 2$, no-GID/no-GNID) proves no Weighted King or Half-Diagonal Lottery of $D[B]$ can lift avoiding $v^*$ in general ($V\setminus N[b_i]=\{v^*\}$ for all $b_i\in C_3$). Exact integer Farkas witnesses at **$|B\cap P|=4$** ($n_P=9$, $\max_Q = 12/25 < 1/2$) and **$|B\cap P|=5$** ($n_P=10$, $\max_Q = 11/23 < 1/2$) pinpoint $|B\cap P|=4$ as the exact algebraic barrier. |
| **3. NEW THEOREMS C-Swap-W & C-DigonW** | **PROVED & VERIFIED** | Out-neighbor-augmented 50/50 source-peeling rules (`W \subseteq N^+(u)`). `C-Swap-W` **kills $C_4$ directly**. Together `C-Swap-W + C-DigonW` cut exhaustive $n=4$ SC escapers from $42 \to 12$ (single 2-disjoint-QK $K_{2,2}$ digon class), and rescue **81.6%** ($n=6$) and **64.5%** ($n=7$) of $\Delta^-\le 3$ SC base escapers (leaving $0.78\%$ / $2.93\%$ of all SC). |

---

## Preliminaries & Exact Notation

All digraphs $D = (V, A)$ are finite and loopless; digons $x \leftrightarrow y$ ($xy, yx \in A$) and sinks ($d^+(v) = 0$) are permitted. For $v \in V$:
$N^+(v) = \{x : v \to x\}$, $N^+[v] = \{v\} \cup N^+(v)$, $N^-(v) = \{x : x \to v\}$, $N^-[v] = \{v\} \cup N^-(v)$, $N(v) = N^+(v) \cup N^-(v)$, $N[v] = \{v\} \cup N(v)$.
$S(D) = \{v \in V : d^-(v) = 0\}$ is the source set; $D$ is *source-free* if $S(D) = \emptyset$.
An independent set $Q \subseteq V$ is a *quasi-kernel* (QK) if $V = \mathrm{reach}_2(Q) = Q \cup N^+(Q) \cup N^+(N^+(Q))$.
$U(u) = V \setminus \mathrm{reach}_2(u)$ is the set of vertices not 2-reached from $u$; $K(D) = \{u \in V : U(u) = \emptyset\}$ is the king set and $B = V \setminus K(D)$ is the non-king set.

**$(P, M, w)$ Farkas Minimax Dual of $\mathrm{JointStrongSim}(D)$:**
$\mathrm{JointStrongSim}(D)$ holds iff there exists $\mu \in \Delta(\mathcal{QK}(D))$ with $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+[Q]] \ge 1/2$ for all $v \in V$. Since $\mathbf{1}[v \in N^+[Q]] - \mathbf{1}[v \in Q] \ge 0$, Farkas' Lemma implies $\mathrm{JointStrongSim}(D)$ fails iff there exist disjoint sets $P, M \subseteq V$ and weights $w : P \cup M \to \mathbb{R}_{>0}$ (extended by $0$ outside $P \cup M$, writing $w_M(v) := w(v)\mathbf{1}[v \in M]$) with $w(P) + w(M) > 0$ such that for every $Q \in \mathcal{QK}(D)$:

```math
w(N^+[Q] \cap P) - w(Q \cap M) \lt \frac{w(P) - w(M)}{2}. \tag{$\star$}
```

When $\alpha(D) \le 2$ and $D$ is source-free, $D$ admits two disjoint QKs $Q_1, Q_2$ (Lane 184), so summing ($\star$) over $Q_1, Q_2$ yields $-w(M) \lt w(P) - w(M)$, hence $w(P) > 0$ automatically.

**$\alpha(H) \le 2$ Weighted Averaging Identity (used throughout):**
For any finite loopless digraph $H$ with $\alpha(H) \le 2$ and vertex weights $w' : V(H) \to \mathbb{R}_{\ge 0}$ of total weight $W' = w'(V(H)) > 0$, let $R_H(x) = V(H) \setminus N_H[x]$. Since every unordered adjacent pair $\{x, y\}$ contributes at least $w'(x)w'(y)$ to $\sum_{x \to y} w'(x)w'(y)$ (and $2w'(x)w'(y)$ for digons) while every non-adjacent pair $\{x, y\}$ contributes $\frac{1}{2}\cdot 2 w'(x)w'(y) = w'(x)w'(y)$ to $\frac{1}{2}\sum_{x \not\sim y} w'(x)w'(y)$:

```math
\sum_{x \in V(H)} w'(x) \left(w'(N^+_H[x]) + \frac{1}{2} w'(R_H(x))\right) \ge \frac{1}{2} (W')^2 + \frac{1}{2} \sum_{x \in V(H)} w'(x)^2 \gt \frac{1}{2} (W')^2. \tag{$\dagger$}
```

Because $\alpha(H) \le 2$, $H[R_H(x)]$ is semicomplete, so whenever $R_H(x) \ne \emptyset$ there exists $y \in R_H(x)$ with $w'(N^+_H[y] \cap R_H(x)) \ge \frac{1}{2} w'(R_H(x))$, giving an independent set $I_x = \{x, y\}$ with $w'(N^+_H[I_x]) \ge w'(N^+_H[x]) + \frac{1}{2} w'(R_H(x))$ (and $I_x = \{x\}$ when $R_H(x) = \emptyset$). In particular, there always exists an independent set $I \subseteq \mathrm{supp}(w')$ of size 1 or 2 with $w'(N^+_H[I]) > W'/2$.

---

## Target 1: Independent Audit of Lane 189 (`sc_b923377a96b09039ee8e4eb7b89cb17574ba5b8347e6ae7141816f14594a0288`)

### 1.1 Audit of Theorem 2.1 & Corollary 2.2 (Weight-Shifting Closure for Semicomplete-$B$)

**Verdict:** **Theorem 2.1 is 100% AIRTIGHT** (for universal minimal counterexamples or GID-free digraphs, including the $w(K_P) = 0$ edge case). **Corollary 2.2 has a precision catch (non-heredity of GID deletion), which we repair and strictly strengthen to a zero-induction theorem for all $\delta^-(D) \ge 1$.**

#### Precision Catch on Corollary 2.2 (Non-Heredity Witness `W8_cor22_nonhered`)
Theorem 2.1 rules out $V \setminus N[u] = \emptyset$ for $u \in B \cap P$ by observing that any $z \in U(u)$ then satisfies $z \to u$ and $N^-(z) \subseteq N^-(u)$ (a GID pair), and invoking minimality of $D$ under GID deletion $D \mapsto D - u$ (using $\delta^-(D) \ge 2$ so $D - u$ stays source-free). However, **deleting $u$ does not preserve $\delta^- \ge 2$, $|B| \le 2$, or semicomplete-$B$**, so one cannot deduce Corollary 2.2 ("every $\alpha(D)\le 2, \delta^-(D)\ge 2$ digraph with acyclic-one-way semicomplete $B$ satisfies $\mathrm{JointStrongSim}(D)$") by induction within that class alone.

**Explicit Witness (`W8_cor22_nonhered`, verified in `verify_all.py` Suite 1):**
$n = 8$, out-neighbor bitmasks `adj = [216, 13, 25, 241, 34, 71, 33, 104]`.
- $\alpha(D) = 2$, $\delta^-(D) = 2$, $B(D) = \{0, 4\}$ is semicomplete (in fact $0 \to 4$), and $u = 0$ satisfies $V \setminus N[0] = \emptyset$ (GID pair with $z \in U(0)$).
- Deleting $u = 0$ yields $D - 0$ with $\delta^-(D - 0) = 1$ and $|B(D - 0)| = 3$, which is **not semicomplete**.

#### Repair & Zero-Induction Upgrade

**Lemma 1.1 (Zero-Induction GID Weight-Transfer Lemma).**
*Let $D = (V, A)$ be any finite loopless digraph (arbitrary $\alpha(D)$, arbitrary $\delta^-(D) \ge 1$, arbitrary digons/sinks) with a Farkas witness $(P, M, w)$ for $\mathrm{JointStrongSim}(D)$. Suppose $z, u \in V$ satisfy $z \to u$ and $N^-(z) \subseteq N^-(u)$. Then for every $Q \in \mathcal{QK}(D)$, $\mathbf{1}[u \in N^+[Q]] \ge \mathbf{1}[z \in N^+[Q]] \ge \mathbf{1}[z \in Q]$. Consequently, if $u \in P$, then:*
1. *If $z \in M$, subtracting $c = \min(w(u), w(z))$ from both $w(u)$ and $w(z)$ preserves ($\star$) and $w'(P') + w'(M') > 0$.*
2. *If $z \notin M$ (or after step 1 reduces $w(z)$ to $0$), moving the remaining weight of $u$ onto $z \in P$ preserves ($\star$) and $w'(P') + w'(M') > 0$, eliminating $u$ from $P$.*

*Proof.* If $z \in N^+[Q]$, then either $z \in Q$ (so $z \to u \implies u \in N^+[Q]$) or $\exists x \in Q$ with $x \to z$ (so $x \in N^-(z) \subseteq N^-(u) \implies x \to u \implies u \in N^+[Q]$). Thus $\mathbf{1}[u \in N^+[Q]] - \mathbf{1}[z \in Q] \ge 0$ and $\mathbf{1}[z \in N^+[Q]] - \mathbf{1}[u \in N^+[Q]] \le 0$ for every $Q \in \mathcal{QK}(D)$. In (1), the RHS $\frac{w(P)-w(M)}{2}$ is unchanged while the LHS decreases by $c(\mathbf{1}[u \in N^+[Q]] - \mathbf{1}[z \in Q]) \ge 0$; we cannot reach $w' \equiv 0$ because $P=\{u\}, M=\{z\}, w(u)=w(z)=c$ would force $c(\mathbf{1}[u \in N^+[Q]] - \mathbf{1}[z \in Q]) \lt 0$, impossible. In (2), $w(P)$ and $w(M)$ are unchanged while the LHS changes by $w(u)(\mathbf{1}[z \in N^+[Q]] - \mathbf{1}[u \in N^+[Q]]) \le 0$. $\square$

**Theorem 1.2 (Zero-Induction Upgrade of Theorem 2.1 / Corollary 2.2).**
*Every finite loopless source-free digraph $D$ with $\alpha(D) \le 2$ (arbitrary $\delta^-(D) \ge 1$, arbitrary digons/sinks) whose non-king set $B = V \setminus K(D)$ is semicomplete and has an acyclic strictly one-way subdigraph satisfies $\mathrm{JointStrongSim}(D)$ directly (zero induction).*

*Proof.* Suppose $(P, M, w)$ is a Farkas witness for $D$. Assign every king $k \in K(D)$ rank $0$, and assign every $b \in B$ its topological rank $\ge 1$ in the acyclic strictly one-way subdigraph on $B$ (so $z \to b, b \not\to z \implies \mathrm{rank}(z) \lt \mathrm{rank}(b)$). Choose a Farkas witness $(P, M, w)$ minimizing $\sum_{v \in P} \mathrm{rank}(v)$ (over $P = \mathrm{supp}_P(w)$).

1. **No $u \in B \cap P$ has $V \setminus N[u] = \emptyset$:** If $V \setminus N[u] = \emptyset$, pick any $z \in U(u) \ne \emptyset$. Then $u \not\to z$, so $z \to u$ (strictly one-way, hence $\mathrm{rank}(z) \lt \mathrm{rank}(u)$) and $N^-(z) \subseteq V \setminus N^+[u] \subseteq N^-(u)$. Applying Lemma 1.1 eliminates $u$ from $P$ and at worst adds $z$ to $P$, strictly decreasing $\sum_{v \in P} \mathrm{rank}(v)$, contradiction.
2. **Case $B \cap P = \emptyset$:** By ($\dagger$) on $(D[P], w)$, some independent set $I \subseteq P$ (a QK since $P \subseteq K(D)$) satisfies $w(N^+[I] \cap P) > w(P)/2 \ge (w(P)-w(M))/2$, contradicting ($\star$).
3. **Case $K_P := K(D) \cap P \ne \emptyset$ and $B_P := B \cap P \ne \emptyset$:** By ($\dagger$) on $(D[K_P], w)$, some QK $I \subseteq K_P$ satisfies $w(N^+[I] \cap P) > w(K_P)/2$, so $w(K_P)/2 \lt (w(K_P)+w(B_P)-w(M))/2 \implies w(B_P) > w(M)$. Order $B_P = \{b_1, \dots, b_k\}$ topologically with respect to strictly one-way arcs, so $i \lt j \implies b_i \to b_j$. Greedily subtract a total of $w(M)$ from $w(b_k), w(b_{k-1}), \dots, w(b_1)$ in reverse order to form $w' \le w$ on $P$ with $w'(P) = w(P) - w(M) > 0$. Let $j^*$ be the largest index with $w'(b_{j^*}) > 0$; then all removed weight $w(M)$ sits on $\{b_{j^*}, \dots, b_k\}$, which is contained in $N^+[b_i]$ for every $b_i \in \mathrm{supp}(w') \cap B_P$ (since $i \le j^*$). Applying ($\dagger$) to $(D[\mathrm{supp}(w')], w')$ yields an independent set $I \subseteq \mathrm{supp}(w')$ with $w'(N^+[I] \cap P) > (w(P)-w(M))/2$. If $|I| = 2$ (a QK since $B$ is semicomplete) or $I \subseteq K_P$, then $w(N^+[I] \cap P) \ge w'(N^+[I] \cap P) > (w(P)-w(M))/2$, contradicting ($\star$). Hence $I = \{b_i\}$ with $i \le j^*$, giving $w(N^+[b_i] \cap P) = w'(N^+[b_i] \cap P) + w(M) > (w(P)+w(M))/2$. By Step 1, $\exists y \in V \setminus N[b_i] \subseteq K(D)$; then $\{b_i, y\} \in \mathcal{QK}(D)$ with $w(\{b_i, y\} \cap M) \le w(M)$ violates ($\star$).
4. **Case $K_P = \emptyset$ ($P = B_P$):** Let $b_1$ be the first vertex in the topological order, so $P = B_P \subseteq N^+[b_1]$ and $w(N^+[b_1] \cap P) = w(P)$. Pick $y \in V \setminus N[b_1] \subseteq K(D)$. By ($\star$) on $\{b_1, y\}$, $w(P) - w_M(y) \lt (w(P)-w(M))/2 \implies w_M(y) > (w(P)+w(M))/2$, so $w(M \setminus \{y\}) \lt (w(M)-w(P))/2$. Since $D$ is source-free with $\alpha(D) \le 2$, $D$ has two disjoint QKs, at least one of which ($Q_1$) omits $y$. Then $w(N^+[Q_1] \cap P) - w(Q_1 \cap M) \ge -w(M \setminus \{y\}) > (w(P)-w(M))/2$, contradicting ($\star$). $\square$

### 1.2 Audit of Theorem 2.3 (Non-Adjacent $|B| = 2$, $U(u_1) \cap U(u_2) = \emptyset$)
**Verdict:** **100% AIRTIGHT.** Because $\{u_1, u_2\}$ is independent and $U(u_1) \cap U(u_2) = \emptyset$, $\{u_1, u_2\}$ is a valid 2-QK, so $\{u_1\}$ and $\{u_2\}$ are the only non-QK non-empty independent sets. Applying ($\dagger$) to $(D[P], w)$ forces some singleton (WLOG $\{u_1\} \subseteq P$) to satisfy $w(N^+[u_1] \cap P) > w(P)/2$. Applying ($\star$) to the valid QK $\{u_1, u_2\}$ forces $u_2 \in M$ with $w(u_2) > w(M)/2$, hence $B \cap P = \{u_1\}$ (acyclic!). The exact same weight-reduction $w'(u_1) = w(u_1) - w(M)$ (when $K_P \ne \emptyset$) or king-$Q$ argument (when $K_P = \emptyset$, noting $K(D) \ne \emptyset$ since $D$ is source-free and $u_1 \not\sim u_2$) contradicts ($\star$) on $\{u_1, u_2\}$. Verified in exact `Fraction` on 30 instances (`verify_all.py` Suite 1).

### 1.3 Audit of Theorem C-Swap
**Verdict:** **100% AIRTIGHT.** Under hypotheses $R(u) \subseteq N^+_{H_u}(S_0)$, $R(u) \cap S_1 \ne \emptyset$, and $S_0 \subseteq \mathrm{reach}_2(S_1)$ (equivalently $S_0 \subseteq N^+_D(N^+_D(S_1) \cap N^+(u))$), the 50/50 pushforward $\frac{1}{2}(\{u\} \cup S_0 \cup \mu_1) + \frac{1}{2}(S_1 \cup \mu_2)$ satisfies:
- **Independence:** Branch 1 has no arcs $u \to S_0 \cup Q_1$ (by def of $H_u$) and no arcs $S_0 \cup Q_1 \to u$ (since $R(u) \subseteq N^+_{H_u}(S_0)$ is disjoint from $S_0 \cup V(H_1)$); Branch 2 is independent in $H'_u = H_u - S_0$. Digons $u \leftrightarrow w$ lie in $N^+(u)$ and are excluded from both branches.
- **2-Reachability:** Branch 1 2-reaches $\{u\} \cup N^+(u)$ via $u$ and $V(H_u)$ via $S_0 \cup Q_1$; Branch 2 2-reaches $V(H'_u)$ via $S_1 \cup Q_2$, $\{u\} \cup N^+(u)$ via $r \in R(u) \cap S_1$ ($r \to u$), and $S_0$ via $S_0 \subseteq \mathrm{reach}_2(S_1)$.
- **Marginals:** $v = u$ has $(\Pr[v\in Q], \Pr[v\in N^+[Q]]) = (1/2, 1)$; $v \in N^+(u)$ has $(0, \ge 1/2)$; $v \in V(H_u)$ inherits the exact Full-Coverage $S(H_u)$-Relaxed 50/50 marginals $(\le 1/2, \ge 1/2)$. Constructively verified in exact `Fraction` on 30 digraphs (15 escapers, 30 digons) in Suite 1.

---

## Target 2: Sealing 100% of $|B| \le 2$ & Semicomplete $|B| \le 3$ ($\alpha(D) \le 2$)

### 2.1 New Theorem 2.1: Complete Zero-Induction Closure of $|V \setminus K(D)| \le 2$ ($\alpha(D) \le 2$)

**Theorem 2.1 (Non-Adjacent $|B| = 2$, $Z = U(u_1) \cap U(u_2) \ne \emptyset$ — Zero-Induction Closure).**
*Every finite loopless source-free digraph $D$ with $\alpha(D) \le 2$ (arbitrary $\delta^-(D) \ge 1$, arbitrary digons/sinks) and non-adjacent non-king set $B = V \setminus K(D) = \{u_1, u_2\}$ with $Z = U(u_1) \cap U(u_2) \ne \emptyset$ satisfies $\mathrm{JointStrongSim}(D)$ directly (zero induction).*

*Proof.* Suppose for contradiction that $\mathrm{JointStrongSim}(D)$ fails, and choose a Farkas witness $(P, M, w)$ minimizing $|B \cap P|$ (where $P = \mathrm{supp}_P(w)$, $P_K = P \cap K(D)$, $P_B = P \cap \{u_1, u_2\}$). Since $B = \{u_1, u_2\}$ is non-adjacent, every non-empty independent set of $D$ other than $\{u_1\}, \{u_2\}, \{u_1, u_2\}$ is a valid QK of $D$.

1. **Each $u_i \in P_B$ has a non-neighbor $y_i \in K(D)$:** Suppose $V \setminus N[u_1] = \{u_2\}$ (so $u_1$ is adjacent to all of $K(D)$). Pick any $z \in Z = U(u_1) \cap U(u_2) \subseteq K(D)$. Since $z \in U(u_1)$, $u_1 \not\to z$, so $z \to u_1$. Moreover, $N^-(z)$ is disjoint from $N^+[u_1]$ (since $z \in U(u_1)$) and from $\{u_2\}$ (since $z \in U(u_2) \implies u_2 \not\to z$), hence $N^-(z) \subseteq V \setminus (N^+[u_1] \cup \{u_2\}) \subseteq N^-(u_1)$. By **Lemma 1.1**, we can transfer $w(u_1)$ onto $z \in K(D)$, strictly reducing $|B \cap P|$, contradicting minimality! Symmetrically, $u_2 \in P_B$ must have a non-neighbor $y_2 \in K(D)$.
2. **Case $|P_B| = 0$:** Contradiction by ($\dagger$) on $(D[P_K], w)$.
3. **Case $|P_B| = 1$ (WLOG $P_B = \{u_1\}$):** Identical to Theorem 1.2 Steps 3–4 using $y_1 \in K(D) \setminus N[u_1]$ (since $\{u_1, y_1\} \in \mathcal{QK}(D)$ and $u_2 \notin P$): if $w(P_K) > 0$, $w(u_1) > w(M)$, set $w'(u_1) = w(u_1) - w(M)$, apply ($\dagger$) to $(D[P], w')$ to get $w(N^+[u_1] \cap P) > (w(P)+w(M))/2$, contradicting ($\star$) on $\{u_1, y_1\}$; if $w(P_K) = 0$, ($\star$) on $\{u_1, y_1\}$ gives $w_M(y_1) > (w(P)+w(M))/2$, contradicted by a QK omitting $y_1$.
4. **Case $P_B = \{u_1, u_2\}$:** By Step 1, $R_K(u_1) := K(D) \setminus N[u_1]$ and $R_K(u_2) := K(D) \setminus N[u_2]$ are both non-empty. Since $\alpha(D) \le 2$ and $u_1 \not\sim u_2$, every $y \in R_K(u_1)$ is adjacent to $u_2$, so $R_K(u_1) \cap R_K(u_2) = \emptyset$. Pick $y_1 \in R_K(u_1)$ and $y_2 \in R_K(u_2)$; then $y_1 \ne y_2$, so $w_M(y_1) + w_M(y_2) \le w(M)$.
   - **Subcase $w(P_K) = 0$ and $w(P) \le w(M)$:** Adding ($\star$) for $\{u_1, y_1\}$ and $\{u_2, y_2\}$ gives $w(P) - (w_M(y_1) + w_M(y_2)) \lt w(P) - w(M) \implies w_M(y_1) + w_M(y_2) > w(M)$, impossible.
   - **Remaining case $w(u_1) + w(u_2) > w(M)$** (automatic when $w(P_K) > 0$ by ($\dagger$) on $P_K$, and complementary to the subcase above when $w(P_K) = 0$):
     - If $w(u_1) \le w_M(y_1)$, set $d_1 = w(u_1)$ and $d_2 = w(M) - w(u_1) \ge w_M(y_2)$, so $w'(u_1) = 0, w'(u_2) = w(u_2) - d_2 > 0$, $W' = w(P) - w(M) > 0$. Applying ($\dagger$) to $(D[\mathrm{supp}(w')], w')$ (which omits $u_1$!) forces $I = \{u_2\}$ and $w(N^+[u_2] \cap P) = w'(N^+[u_2] \cap P) + d_2 > W'/2 + w_M(y_2)$, contradicting ($\star$) on $\{u_2, y_2\}$. Symmetrically, $w(u_2) > w_M(y_2)$.
     - Therefore $w(u_1) > w_M(y_1)$ and $w(u_2) > w_M(y_2)$. Since $w_M(y_1) + w_M(y_2) \le w(M) \lt w(u_1) + w(u_2)$, choose $d_1, d_2$ with $w_M(y_1) \le d_1 \le w(u_1)$, $w_M(y_2) \le d_2 \le w(u_2)$, and $d_1 + d_2 = w(M)$. Set $w'(u_i) = w(u_i) - d_i \ge 0$ and $w'(x) = w(x)$ on $P_K$, so $W' = w'(P) = w(P) - w(M) > 0$.
     - For every $x \in P_K$: if $R_P(x) = \emptyset$, $w'(N^+_P[x]) \le w(N^+[x] \cap P) \lt W'/2$; if $R_P(x) \ne \emptyset$, some $y \in R_P(x)$ gives a valid QK $\{x, y\} \subseteq P$ with $w'(N^+_P[x]) + \frac{1}{2} w'(R_P(x)) \le w(N^+[\{x, y\}] \cap P) \lt W'/2$.
     - For $u_1$: write $R_P(u_1) = \{u_2\} \sqcup R'_1$ where $R'_1 = R_K(u_1) \cap P$. If $R'_1 = \emptyset$, then $w'(N^+_P[u_1]) = w(N^+[u_1] \cap P) - d_1 \lt W'/2 + w_M(y_1) - d_1 \le W'/2$; if $R'_1 \ne \emptyset$, some $y \in R'_1$ gives a valid QK $\{u_1, y\} \subseteq P$ (disjoint from $M$) with $w'(N^+_P[u_1]) + \frac{1}{2} w'(R'_1) \le w(N^+[\{u_1, y\}] \cap P) \lt W'/2$. In both cases:
       ```math
       w'(N^+_P[u_1]) + \frac{1}{2} w'(R_P(u_1)) \lt \frac{W'}{2} + \frac{1}{2} w'(u_2),
       ```
       and symmetrically $w'(N^+_P[u_2]) + \frac{1}{2} w'(R_P(u_2)) \lt \frac{W'}{2} + \frac{1}{2} w'(u_1)$.
     - Multiplying each bound by $w'(x) \ge 0$, summing over $x \in P$ (strict inequality since $W' > 0$), and comparing with ($\dagger$):
       ```math
       \frac{1}{2}(W')^2 + \frac{1}{2}\sum_{x \in P} w'(x)^2 \lt \frac{1}{2}(W')^2 + w'(u_1) w'(u_2)
       \implies \frac{1}{2}\big(w'(u_1) - w'(u_2)\big)^2 + \frac{1}{2}\sum_{x \in P_K} w'(x)^2 \lt 0,
       ```
       a contradiction! $\square$

**Corollary 2.2 (100% Zero-Induction Closure of $|V \setminus K(D)| \le 2$ for $\alpha(D) \le 2$).**
*Combining Lane 188 Theorem A1 ($|B| \le 1$), Theorem 1.2 (adjacent $|B| = 2$), Lane 189 Theorem 2.3 (non-adjacent $|B| = 2, Z = \emptyset$), and Theorem 2.1 (non-adjacent $|B| = 2, Z \ne \emptyset$), EVERY finite loopless source-free digraph $D$ with $\alpha(D) \le 2$ and $|V \setminus K(D)| \le 2$ (arbitrary $\delta^-(D) \ge 1$, arbitrary digons/sinks) satisfies $\mathrm{JointStrongSim}(D)$ directly.*

**Exact `Fraction` Verification (`verify_all.py` Suite 2):**
- **1,000 / 1,000** random non-adjacent $|B| = 2, Z \ne \emptyset$ digraphs ($n \in [5, 10]$; 642 with $\delta^- = 1$, 358 with $\delta^- \ge 2$, 25 with no-GID/no-GNID/$\delta^- \ge 2$) certified in exact `Fraction` arithmetic.
- Exact kings-only failure witness ($n=9, B=\{7, 8\}$): $t^*_{\mathrm{kings}} = 2/5 \lt 1/2$, while $t^*_{\mathrm{full}} = 5/8 \ge 1/2$, confirming that 2-QKs are genuinely necessary.

---

### 2.2 New Theorem 2.3: Zero-Induction Closure of Semicomplete $|B| \le 3$ (One-Way $C_3$) & Sharp $|B \cap P| = 4$ Barrier

**Theorem 2.3 (Zero-Induction Closure of Semicomplete $|B| \le 3$, $\alpha(D) \le 2$).**
*Every finite loopless source-free digraph $D$ with $\alpha(D) \le 2$ (arbitrary $\delta^-(D) \ge 1$, arbitrary digons/sinks) whose non-king set $B = V \setminus K(D)$ is semicomplete of size $|B| \le 3$ satisfies $\mathrm{JointStrongSim}(D)$ directly (zero induction).*

*Proof.* Choose a Farkas witness $(P, M, w)$ minimizing $|B \cap P|$. By Theorem 1.2, $D[B \cap P]$ must contain a strictly one-way cycle, which forces $B \cap P = B = \{b_0, b_1, b_2\}$ with strictly one-way $C_3$ ($b_0 \to b_1 \to b_2 \to b_0$) and $w_i := w(b_i) > 0$. Since every vertex of $C_3$ 2-reaches all of $C_3$, $U(b_i) \subseteq K(D)$ for all $i \in \{0, 1, 2\}$. Thus if $V \setminus N[b_i] = \emptyset$, picking $z \in U(b_i) \subseteq K(D)$ gives a GID pair $(z, b_i)$, and Lemma 1.1 transfers $w(b_i)$ to $z \in K(D)$, strictly reducing $|B \cap P|$ — contradiction! Hence every $b_i$ has a non-neighbor $y_i \in K(D) \setminus N[b_i]$.

Assume WLOG $w_0 = \max(w_0, w_1, w_2)$. Let $W_B = w_0 + w_1 + w_2$, $K_P = K(D) \cap P$, $W_K = w(K_P)$, $W_P = W_B + W_K$, $W' = W_P - w(M)$, and $S_i = K_P \setminus N^+[b_i] = \{x \in K_P : x \to b_i\}$ ($i = 0, 1, 2$), $S = S_0 \cup S_1 \cup S_2$.

1. **Proof that $w(S_0) > 0$ (and hence $W_K > 0$, $W_B > w(M)$, $W' > 0$):**
   Suppose $w(S_0) = 0$, so $N^+[b_0] \cap P = \{b_0, b_1\} \cup K_P$ has weight $w_0 + w_1 + W_K$.
   - If $y_0 \ne y_2$: $w_M(y_0) + w_M(y_2) \le w(M)$, and adding ($\star$) for $\{b_0, y_0\}$ and $\{b_2, y_2\}$ gives $(w_0 + w_1 + W_K) + (w_2 + w_0) \lt W_P - w(M) + w_M(y_0) + w_M(y_2) \le W_P \implies w_0 \lt 0$, contradiction.
   - If $y_0 = y_2$: if $b_2$ has an in-neighbor $k_2 \in K(D)$, then $k_2 \ne y_0$ (as $y_0 \not\sim b_2$), so $w_M(y_0) + w_M(k_2) \le w(M)$, and adding ($\star$) for $\{b_0, y_0\}$ and $\{k_2\}$ gives $(w_0 + w_1 + W_K) + w_2 \lt W_P$, contradiction. If $b_2$ has no in-neighbor in $K(D)$, then $b_2 \to k$ for all $k \in K(D) \setminus \{y_0\}$ (so $w(S_2) = 0$!), and since $y_0 \in U(b_2)$ cannot be a source in $D$ and is non-adjacent to $b_0, b_2$, we must have $b_1 \to y_0$; thus $y_1 \ne y_0$, so adding ($\star$) for $\{b_2, y_0\}$ ($w(S_2) = 0$) and $\{b_1, y_1\}$ gives $(w_2 + w_0 + W_K) + (w_1 + w_2) \lt W_P \implies w_2 \lt 0$, contradiction.
   Thus $w(S_0) > 0$, so $W_K > 0$; ($\dagger$) on $K_P$ gives $W_B > w(M)$, hence $W' = W_K + W_B - w(M) > 0$.

2. **Lower bounds on $w(S_i)$:** For each $i \in \{0, 1, 2\}$, ($\star$) on $\{b_i, y_i\}$ gives $w_i + w_{i+1} + W_K - w(S_i) = w(N^+[b_i] \cap P) \lt \frac{W_P - w(M)}{2} + w_M(y_i) \le \frac{W_P + w(M)}{2}$, which rearranges to:
   ```math
   w(S_i) \gt \frac{W'}{2} - w_{i+2} \qquad (i = 0, 1, 2 \bmod 3).
   ```

3. **Averaging on $D[K_P]$ forces $W' \lt 2 W_B$:** For every $x \in K_P$, let $f(x) = w(N^+[x] \cap B) = \sum_{i : x \in S_i} w_i$. By ($\star$) on $I_x \subseteq K_P$, $f(x) + w(N^+_{K_P}[x]) + \frac{1}{2} w(R_{K_P}(x)) \lt W'/2$. Multiplying by $w(x)$, summing over $K_P$, and applying ($\dagger$) on $D[K_P]$:
   ```math
   \frac{1}{2} W_K^2 + \sum_{i=0}^2 w_i w(S_i) \lt \frac{1}{2} W_K W'.
   ```
   Substituting $w(S_i) > \frac{W'}{2} - w_{i+2}$ and multiplying by $2$:
   ```math
   W_K^2 + W' W_B - 2(w_0 w_1 + w_1 w_2 + w_2 w_0) \lt W_K(W_K + W_B - w(M))
   \implies w_0^2 + w_1^2 + w_2^2 \lt w(M)(W_B - W_K).
   ```
   Since $w_0^2 + w_1^2 + w_2^2 > 0$, we get $w(M) > 0$ and $W_K \lt W_B$, hence $W' = W_K + W_B - w(M) \lt 2 W_B$.

4. **Averaging on $D[S]$ and $D[S_0]$ gives the contradiction:** Since $w(S) \ge w(S_0) > 0$, applying the same ($\dagger$) averaging to $D[S]$ yields $\frac{1}{2} w(S)^2 + \sum_{i=0}^2 w_i w(S_i) \lt \frac{1}{2} w(S) W'$, so:
   ```math
   w(S)^2 - W' w(S) + W' W_B - 2(w_0 w_1 + w_1 w_2 + w_2 w_0) \lt 0.
   ```
   For this quadratic in $w(S)$ to take a negative value, its discriminant must be strictly positive:
   $(W' - 2W_B)^2 > 4W_B^2 - 8(w_0 w_1 + w_1 w_2 + w_2 w_0) = 4(w_0^2 + w_1^2 + w_2^2)$. Since $W' \lt 2 W_B$, taking square roots gives:
   ```math
   W' \lt 2 W_B - 2\sqrt{w_0^2 + w_1^2 + w_2^2}.
   ```
   On the other hand, since $w(S_0) > 0$ and every $x \in S_0$ points to $b_0$, applying ($\dagger$) to $D[S_0]$ yields $w_0 + \frac{w(S_0)}{2} \lt \frac{W'}{2} \implies w(S_0) \lt W' - 2 w_0$. Combining with $w(S_0) > \frac{W'}{2} - w_2$ gives $W' > 4 w_0 - 2 w_2$. Combining the upper and lower bounds on $W'$:
   ```math
   4 w_0 - 2 w_2 \lt 2(w_0 + w_1 + w_2) - 2\sqrt{w_0^2 + w_1^2 + w_2^2}
   \implies (w_0 - w_1) + (w_0 - w_2) + \left(\sqrt{w_0^2 + w_1^2 + w_2^2} - w_2\right) \lt 0,
   ```
   impossible because $w_0 = \max(w_0, w_1, w_2) \ge w_1, w_2 \ge 0$! $\square$

#### Why Weighted-King / Half-Diagonal Lifting Fails & The Exact $|B \cap P| = 4$ Algebraic Barrier
1. **No $v^*$-avoiding lift exists in general:** Witness `W10_C3_all_vstar` ($n = 10$, SC, $\alpha \le 2$, $\delta^- \ge 2$, no-GID, no-GNID, $B = \{0, 1, 2\}$ one-way $C_3$, verified in Suite 3) has $V \setminus N[b_i] = \{v^* = 3\}$ for **all three** $b_i \in B$. Thus every QK intersecting $B$ must contain $v^*$; neither a Weighted King nor a Half-Diagonal Lottery of $D[B \cap P]$ can lift to a QK lottery avoiding $v^*$. (Nonetheless `W10_C3_all_vstar` satisfies $\mathrm{JointStrongSim}$ with $t^* = 7/11$ via Theorem 2.3!)
2. **Sharp algebraic threshold at $|B \cap P| = 4$:** In the abstract $(B_P, K_P, v^*)$ Farkas model (where $B_P$ is semicomplete, $K_P$ has $\alpha(K_P) \le 2$, every $b \in B_P$ is adjacent to all of $P$ and has an in-neighbor in $K_P$, and the available QKs are $\{\{b, v^*\} : b \in B_P\} \cup \mathcal{I}(K_P)$), Theorem 2.3 proves $t^* \ge 1/2$ unconditionally for $|B_P| \le 3$, whereas **$|B_P| = 4$ already admits exact Farkas obstructions** (verified in exact integer arithmetic in Suite 3):
   - **$|B_P| = 4$ witness ($n_P = 9$):** `adjP = [490, 476, 433, 372, 449, 210, 4, 328, 96]`, integer weights $w = [4, 2, 5, 4, 1, 2, 0, 0, 0]$, $w_M(v^*) = 7$ (total $25$), giving $\max_Q = \mathbf{12/25} \lt 1/2$.
   - **$|B_P| = 5$ witness ($n_P = 10$):** `adjP = [756, 885, 632, 963, 936, 8, 944, 294, 37, 416]`, integer weights $w = [3, 2, 2, 5, 4, 0, 0, 1, 0, 0]$, $w_M(v^*) = 6$ (total $23$), giving $\max_Q = \mathbf{11/23} \lt 1/2$.
   - Thus pushing beyond $|B| = 3$ requires using **additional global structure** beyond $(B_P, K_P, v^*)$ alone (such as $Q = \{v^*\}$'s out-neighborhood in $K_P$ or non-king witnesses $U(b_i)$).

---

## Target 3: Augmented Source-Peeling Beyond Theorem C & C-Swap

For a vertex $u \in V(D)$ in a source-free digraph $D$, recall $H_u = D - N^+[u]$, $R(u) = N^-(u) \setminus N^+[u]$, $S_0 = S(H_u)$, $H_1 = H_u - N^+_{H_u}[S_0]$, $H'_u = H_u - S_0$, $S_1 = S(H'_u)$, $H_2 = H'_u - N^+_{H'_u}[S_1]$.

### New Theorem 3.1 (`C-Swap-W`: Out-Neighbor-Augmented Theorem C-Swap)
*Suppose there exists an independent set $W \subseteq N^+(u)$ (possibly $W = \emptyset$) such that:*
1. $R(u) \subseteq N^+_{H_u}(S_0)$ and $R(u) \cap S_1 \ne \emptyset$;
2. $N(W) \cap S_1 = \emptyset$ (no arcs between $W$ and $S_1$);
3. *Letting $H'_2 := H_2 - N^+_D(W)$, we have $N^-_D(W) \cap V(H'_2) = \emptyset$;*
4. $S_0 \subseteq \mathrm{reach}_2(S_1 \cup W)$ *in $D$.*

*If $H_1$ and $H'_2$ satisfy Full-Coverage $S(\cdot)$-Relaxed $\mathrm{JointStrongSim}$ (distributions $\mu_1, \mu'_2$), then*
```math
\mu := \frac{1}{2}\big(\{u\} \cup S_0 \cup \mu_1\big) + \frac{1}{2}\big(W \cup S_1 \cup \mu'_2\big)
```
*certifies $\mathrm{JointStrongSim}(D)$.*

*Proof.* Branch 1 is independent and 2-reaches $V(D)$ exactly as in Theorem C-Swap. In Branch 2 ($W \cup S_1 \cup Q'_2$): $W, S_1, Q'_2$ are independent, $N(W) \cap S_1 = \emptyset$ by (2), no arcs $S_1 \leftrightarrow V(H'_2)$ (as $V(H'_2) \subseteq V(H_2)$ and $S_1 = S(H'_u)$), no arcs $W \to V(H'_2)$ by definition of $H'_2$, and no arcs $V(H'_2) \to W$ by (3). For 2-reachability of Branch 2: any $s \in S(H'_2)$ has an in-neighbor in $N^+_{H'_u}(S_1) \cup (N^+_D(W) \cap V(H'_u))$ (otherwise $s \in S_0 \cup S_1$), so $W \cup S_1 \cup Q'_2$ 2-reaches $V(H'_u)$; $r \in R(u) \cap S_1$ 1-reaches $u$ and 2-reaches $N^+(u)$; $W \cup S_1$ 2-reaches $S_0$ by (4). For marginals: $v \in W \subseteq N^+(u)$ has $v \notin Q^{(1)}, v \in N^+[Q^{(1)}]$ (via $u \to v$) and $v \in Q^{(2)}$, so $(\Pr[v\in Q], \Pr[v\in N^+[Q]]) = (1/2, 1)$; $v \in N^+_D(W) \cap V(H_2)$ has $(\le 1/2, \ge 1/2)$ in Branch 1 and $(0, 1)$ in Branch 2, giving $(\le 1/4, \ge 3/4)$; all other vertices match Theorem C-Swap. $\square$

### New Theorem 3.2 (`C-DigonW`: Digon-Augmented Theorem C)
*Suppose $R(u) \subseteq S_0 \cup N^+_{H'_u}(S_1)$ and there exists an independent set $W \subseteq N^+(u)$ such that:*
1. $(R(u) \cap S_0) \cup (N^-(u) \cap W) \ne \emptyset$ *(either $R(u) \cap S_0 \ne \emptyset$ or $W$ contains a digon neighbor $w \leftrightarrow u$);*
2. $N(W) \cap S_0 = \emptyset$;
3. *Letting $H'_1 := H_1 - N^+_D(W)$, we have $N^-_D(W) \cap V(H'_1) = \emptyset$.*

*If $H'_1$ and $H_2$ satisfy Full-Coverage $S(\cdot)$-Relaxed $\mathrm{JointStrongSim}$ (distributions $\mu'_1, \mu_2$), then $\mu := \frac{1}{2}(W \cup S_0 \cup \mu'_1) + \frac{1}{2}(\{u\} \cup S_1 \cup \mu_2)$ certifies $\mathrm{JointStrongSim}(D)$.*

*Proof.* Symmetric to Theorem 3.1: Branch 1 ($W \cup S_0 \cup Q'_1$) is independent by (2)–(3) and 2-reaches $V(H_u)$ via $W \cup S_0 \cup Q'_1$ and $\{u\} \cup N^+(u)$ via $x \in (R(u) \cap S_0) \cup (N^-(u) \cap W)$ ($x \to u$). Branch 2 ($\{u\} \cup S_1 \cup Q_2$) is independent since $R(u) \subseteq S_0 \cup N^+_{H'_u}(S_1)$, and 2-reaches $\{u\} \cup N^+(u)$ via $u$, $V(H'_u)$ via $S_1 \cup Q_2$, and $S_0$ via $u \to N^+(u) \to S_0$ (as $D$ is source-free and $S_0 = S(H_u)$). Marginals hold identically. $\square$

### Quantitative Impact on $\Delta^-(D) \le 3$ Strongly Connected Digraphs

| Benchmark ($SC$, $\Delta^- \le 3$) | Base Escapers `{GID_sf, GNID_sf, C, U**}` | Rescued by `C-Swap` | Rescued by `C-Swap-W` | Rescued by `C-DigonW` | Remaining Escapers (`C-Swap-W + C-DigonW`) |
|---|---:|---:|---:|---:|---:|
| **Exhaustive $n = 2$** ($1$ SC) | $0$ | — | — | — | **$0$** |
| **Exhaustive $n = 3$** ($18$ SC) | $0$ | — | — | — | **$0$** |
| **Exhaustive $n = 4$** ($1,606$ SC) | $42$ | $0$ ($0.0\%$) | $6$ ($C_4$ killed!) | $24$ | **$12$** (1 iso class: 2-disjoint-QK $K_{2,2}$ digon graph) |
| **Random $n = 6$** ($21,696$ SC) | $925$ | $254$ ($27.5\%$) | $545$ ($58.9\%$) | $384$ ($41.5\%$) | **$170$** ($18.4\%$ of base; **$0.78\%$** of all SC) |
| **Random $n = 7$** ($18,069$ SC) | $1,494$ | $234$ ($15.7\%$) | $617$ ($41.3\%$) | $459$ ($30.7\%$) | **$530$** ($35.5\%$ of base; **$2.93\%$** of all SC) |

- **$C_4$ ($n=4, \delta^-=1$):** Killed directly by `C-Swap-W` ($u = 0, W = \{1\} \subseteq N^+(0)$).
- **Remaining $n = 4$ escapers (12 labeled copies):** All isomorphic to `adj = [12, 12, 2, 1]` ($0 \leftrightarrow 3, 1 \leftrightarrow 2, 0 \to 2, 1 \to 3$), where $H_u$ is either a single vertex or a digon $C_2$ (source-free!), closed trivially by the 50/50 2-QK partition $\{0, 1\} \sqcup \{2, 3\}$.
- **$C_5(1, 2)$ ($n=5, \delta^-=2$):** Escapes all 1-vertex source-peeling rules because $H_u \cong K_2$ ($3 \to 4$) has $R(u) = \{3, 4\} = S_0 \cup S_1$ and every $w \in N^+(u)$ is adjacent to $S_1$; closed directly as an all-king / $\alpha(D) = 1$ regular tournament via uniform $1/5$ king lottery.
