# Universal `Exist-CL` on Weighted Tournaments & Direct Integral SQK Minimum-Counterexample Reductions

All artifacts in this lane live strictly under `scratch/sqk-lane-existcl-tourn-and-integral-mince/` with zero tracked repository modifications. Every theorem witness and reduction lift is certified in exact integer / `fractions.Fraction` arithmetic by `verify_all.py` (exit code 0).

---

## Executive Summary

| Target | Result | Status |
| :--- | :--- | :--- |
| **Target 1 — `R_in` ($\exists v \in N^-[k^*]$)** | **SHARPLY REFUTED** on strict tournaments (zero digons) at exact minimum $n = 5$ ($T^{\mathrm{Rin}}_5$: `R_in = 2/5`, $w > 0$: `7/17`) + infinite family $T^{\mathrm{Rin}}_{2m+3}$ driving `R_in = (m+1)/(3m+2) -> 1/3`; proved `R_in` holds for all $n \le 4$. | **PROVED** |
| **Target 1 — `R_min_inB` ($\exists v \in B$ min $\lvert N^-_B(v)\rvert$)** | **SHARPLY REFUTED** on strict tournaments (zero digons) at $n = 13$ ($T^{\mathrm{RminB}}_{13}$: `R_min_inB = 16/41 < 1/2`, $w > 0$: `1606/4113 < 1/2`), while `King(T[B])` and `Exist-CL` succeed (`37/41`). | **PROVED** |
| **Target 1 — `Exist-CL` on Weighted Semicomplete Digraphs** | **PROVED** unconditional closure (arbitrary digons) for: (a) zero-coverage pivots via lexicographical max-out-degree king lift; (b) any $v \in B$ whose $T[B_v]$ has a dominating vertex (closing all strict tournaments with $\lvert \mathrm{SrcSCC}(T[B])\rvert \le 6$ or $\lvert B\rvert \le 6$, and explaining why `R_min_inB` cannot fail before $\lvert B\rvert \ge 7$); (c) exact necessary obstructions for any `Exist-CL` counterexample (killer transitivity, no source in $T[B_v]$, weighted averaging $> w(G_v)/2$, positive-weight complement $R(v, z)$). General `Exist-CL` (and `King(T[B])` / `Source-SCC(T[B])`) remains **OPEN** with 0 failures across all SA & structured Paley/equivariant attacks. | **PROVED (partial) / OPEN (general)** |
| **Target 2 — Direct Integral SQK Min-CE Reductions** | **PROVED** unconditionally for Full Integral SQK ($\lvert Q\rvert \le \lfloor n/2\rfloor$, arbitrary digons & sinks): **Lemma 2.0** (Covered-Source Half-Completion), **Thm 2.1** (Transitive-Out Arc Deletion + Cor. 2.1a Closed-In-Dominated Vertex Elimination), **Thm 2.2** (Complete Zero-Digons Reduction), **Thm 2.3** (3-Cycle Fan: all $n$ for $d^-(w) = 1$, all even $n$ for $d^-(w) \ge 2$), and **Thm 2.4** (1-Cut-Vertex Reduction: closes all parities except the sharp $T_{01}$-SQK boundary; unconditionally reduces to 2-vertex-connectedness inside any class closed under induced subdigraphs & $T_{01}$-SQK). | **PROVED** |

---

## Target 1: `Exist-CL`, `R_in`, and `R_min_inB` on Weighted Tournaments & Semicomplete Digraphs

### Setup & Exact Equivalence on Semicomplete Digraphs
Let $(T, w)$ be a finite loopless weighted semicomplete digraph (arbitrary digons allowed; a *strict tournament* has zero digons) with $w : V(T) \to \mathbb{R}_{\ge 0}$ and $W = w(V(T)) > 0$. Define:
- $G = K_{1/2}(T) = \{u \in V(T) : w(N^+_T[u]) \ge W/2\}$ (good vertices; always non-empty since $\sum_u w(u)\,w(N^+_T[u]) \ge \frac{1}{2}W^2 + \frac{1}{2}\sum_u w(u)^2 > \frac{1}{2}W^2$),
- $B = V(T) \setminus G = \{u \in V(T) : w(N^+_T[u]) < W/2\}$ (bad vertices),
- $k^* \in \arg\max_{u \in V(T)} w(N^+_T[u])$.

For any pivot $v \in V(T)$, let $H_v = T - N^+_T[v]$. Because $T$ is semicomplete:
- If $V(H_v) = \emptyset$, the unique QK $Q' = \emptyset$ of $H_v$ lifts to $Q = \{v\}$ with coverage $w(N^+_T[v]) = W$.
- If $V(H_v) \ne \emptyset$, every vertex $u \in V(H_v)$ satisfies $u \to v$, so every QK of $H_v$ is a singleton $\{u\}$ with $u \in \mathrm{King}(H_v)$, and its CL-lift to $T$ is $\{u\}$ itself with coverage $w(N^+_T[u])$.

Thus $\mathrm{best\_lift}(v) = \max_{u \in \mathrm{King}(H_v)} w(N^+_T[u]) / W$ (or $1$ if $V(H_v) = \emptyset$), and **`Exist-CL` holds on $(T, w)$** iff $\exists v \in V(T)$ with either $V(H_v) = \emptyset$ or $\mathrm{King}(H_v) \cap G \ne \emptyset$.

---

### (a) PROVED Theorems & Sharp Refutations (Target 1)

#### Theorem 1.1 (Sharp Refutation of `R_in` on Strict Tournaments, Exact Minimum $n = 5$)
1. **Refutation at $n = 5$ ($T^{\mathrm{Rin}}_5$, zero digons):** On $V = \{0, 1, 2, 3, 4\}$ with $0 \to \{1, 2, 3\}$, directed 3-cycle $1 \to 2 \to 3 \to 1$, $\{1, 2, 3\} \to 4$, and $4 \to 0$:
   - With $w = (2, 1, 1, 1, 0)$ ($W = 5$): $k^* = 0$ is unique ($w(N^+[0]) = 5/5 = 1$), $G = \{0\}$, $B = \{1, 2, 3, 4\}$ (all with coverage $2/5 < 1/2$). Since $N^-[0] = \{0, 4\}$, we have $H_0 = \{4\}$ ($\mathrm{King}(H_0) = \{4\}$, lift $2/5$) and $H_4 = \{1, 2, 3\}$ ($\mathrm{King}(H_4) = \{1, 2, 3\}$, lift $2/5$), so exact `R_in = 2/5 < 1/2` while `Exist-CL = 1` (pivots $v \in \{1, 2, 3\}$).
   - With strictly positive weights $w = (20, 10, 10, 10, 1)$ ($W = 51$): unique $k^* = 0$, exact `R_in = 21/51 = 7/17 < 1/2`, `Exist-CL = 50/51`.
2. **Infinite Family $T^{\mathrm{Rin}}_{2m+3} \to 1/3$ ($m \ge 1$, zero digons):** Replace the 3-cycle $\{1, 2, 3\}$ by any regular tournament $R_{2m+1}$ of weight $1$ per vertex, set $w(k^*) = m + 1$, $w(b_0) = 0$ ($W = 3m + 2$), with $k^* \to R_{2m+1} \to b_0 \to k^*$. Then $k^*$ is unique ($w(N^+[k^*]) = W$), every $x \in R_{2m+1}$ has coverage $(m+1)/(3m+2) < 1/2$, and $b_0$ has coverage $(m+1)/(3m+2) < 1/2$. Thus $N^-[k^*] = \{k^*, b_0\}$ gives exact `R_in = (m+1)/(3m+2) -> 1/3` (and strictly positive perturbation $w' = 100w + \mathbf{1}_{b_0}$ stays $< 1/2$).
3. **Exact Minimality ($n \le 4$ always satisfies `R_in`):** Let $T$ be any weighted tournament on $n \le 4$ vertices with $k^* \in \arg\max_u w(N^+_T[u])$ ($w(N^+_T[k^*]) > W/2$).
   - If $\lvert N^-(k^*)\rvert = 0$, $v = k^*$ has $H_{k^*} = \emptyset$ and succeeds.
   - If $\lvert N^-(k^*)\rvert = 1$, say $\{b\}$: if $b \in G$, $v = k^*$ succeeds. If $b \in B$, then $w(b) + w(k^*) \le w(N^+[b]) < W/2$, so $w(N^+(k^*)) > W/2$. Since $\lvert N^+(k^*)\rvert \le 2$:
     - If $N^+(k^*) = \{x\}$: $w(x) > W/2 \implies x \in G$, and $b \in B$ forces $x \to b$, so $H_b = \{x\}$ and $v = b$ succeeds.
     - If $N^+(k^*) = \{x, y\}$ with $x \to y$: $w(x) + w(y) > W/2 \implies x \in G$. If $x \to b$, then $x$ is the unique king of $H_b \in \{\{x\}, \{x, y\}\}$ and $v = b$ succeeds. If $b \to x$, then $b \in B$ forces $w(b) + w(k^*) + w(x) < W/2$, hence $w(y) > W/2 \implies y \in G$ and $y \to b$, so $H_b = \{y\}$ and $v = b$ succeeds.
   - If $\lvert N^-(k^*)\rvert = 2$ ($n = 4$), say $\{a, b\}$ with $a \to b$ and $N^+(k^*) = \{x\}$: $a$ is the unique king of $H_{k^*}$. If $a \in G$, $v = k^*$ succeeds; if $a \in B$, then $w(a)+w(b)+w(k^*) < W/2 \implies w(x) > W/2 \implies x \in G$ and $x \to a$, so $H_a = \{x\}$ and $v = a \in N^-[k^*]$ succeeds.
   - If $\lvert N^-(k^*)\rvert = 3$ ($n = 4$): $k^*$ is a sink with $w(k^*) > W/2$, so every vertex beats $k^*$ and lies in $G$, hence $v = k^*$ succeeds. $\blacksquare$

#### Theorem 1.2 (Sharp Refutation of `R_min_inB` on Strict Tournaments)
The 13-vertex strict tournament $T^{\mathrm{RminB}}_{13}$ (zero digons, exact bitmasks in `verify_all.py` Suite 2) with integer weights $w = (4, 1, 10, 6, 0, 10, 6, 0, 0, 0, 4, 0, 0)$ ($W = 41$, $\lvert G\rvert = 3$, $\lvert B\rvert = 10$) satisfies exact `R_min_inB = 16/41 < 1/2`, while `King(T[B]) = 37/41 > 1/2` and `Exist-CL = 37/41 > 1/2`. Scaling to strictly positive weights $w' = 100 w + \mathbf{1}$ preserves `R_min_inB = 1606/4113 < 1/2` and `Exist-CL = 1237/1371 > 1/2`.

#### Theorem 1.3 (Unconditional `Exist-CL` Closure & Structural Obstructions for Weighted Semicomplete Digraphs, Arbitrary Digons)
Let $(T, w)$ be any weighted semicomplete digraph (arbitrary digons allowed), $G = K_{1/2}(T)$, $B = V(T) \setminus G$, and for $v \in V(T)$ let $H_v = T - N^+_T[v]$, $G_v = G \cap V(H_v)$, $B_v = B \cap V(H_v)$.
1. **Lemma (Killer Transitivity & Lex-Max King Lift, Arbitrary Digons):** In any semicomplete digraph $H$, if $g \in V(H)$ fails to reach $x \in V(H)$ in $\le 2$ steps ("$x$ kills $g$"), then $g \not\to x$ (so $x \to g$) and every $y \in N^+_H(g)$ satisfies $y \not\to x$ (so $x \to y$), giving $N^+_H[g] \subseteq N^+_H(x)$ and $\lvert N^+_H(x)\rvert \ge \lvert N^+_H(g)\rvert + 1$. Consequently:
   - Every non-king $g$ of $H$ is killed by some $z \in \mathrm{King}(H)$.
   - Any lexicographical maximizer $z^*$ of $(w(N^+_H[u]), \lvert N^+_H(u)\rvert)$ is a king of $H$ with $w(N^+_H[z^*]) \ge \frac{1}{2} w(H)$ (strictly $> \frac{1}{2}w(H)$ if $w(H) > 0$).
2. **(a) Zero-Coverage Pivot Closure:** If $\exists v \in V(T)$ with $w(N^+_T[v]) = 0$, then $w(H_v) = W$, so the lex-max king $z^* \in \mathrm{King}(H_v)$ satisfies $w(N^+_T[z^*]) \ge w(N^+_{H_v}[z^*]) > W/2$, hence $v$ succeeds for `Exist-CL`.
3. **(b) Dominating-Vertex-in-$B_v$ Closure (Closing $\lvert B\rvert \le 6$ and $\lvert\mathrm{SrcSCC}(T[B])\rvert \le 6$):** If $B = \emptyset$, every $v \in V(T)$ succeeds. Otherwise, if $\exists v \in B$ such that $B_v = \emptyset$ or $T[B_v]$ has a dominating vertex $b_1 \in B_v$ ($B_v \subseteq N^+_T[b_1]$), then **$v$ succeeds for `Exist-CL`**.
   *Proof:* Suppose for contradiction that $v$ fails, so $\mathrm{King}(H_v) \subseteq B_v$ (and $H_v \ne \emptyset$ since $w(H_v) = W - w(N^+_T[v]) > W/2$). Since $B_v = \emptyset$ is immediate, assume $b_1 \in B_v$ dominates $B_v$. By Killer Transitivity, every $g \in G_v$ is killed in $H_v$ by some $z \in \mathrm{King}(H_v) \subseteq B_v$. If $z = b_1$, then $b_1 \to g$. If $z \ne b_1$, then $b_1 \to z$ prevents $g \to b_1$ (else $g \to b_1 \to z$ is a 2-path in $H_v$), so semicompleteness forces $b_1 \to g$. Thus $H_v = G_v \cup B_v \subseteq N^+_T[b_1]$, yielding $w(N^+_T[b_1]) \ge w(H_v) > W/2$, contradicting $b_1 \in B$. $\blacksquare$
   *Corollary:* In any strict tournament $(T, w)$, if $\lvert \mathrm{SrcSCC}(T[B])\rvert \le 6$ (in particular if $\lvert B\rvert \le 6$), then the minimum in-degree in $\mathrm{SrcSCC}(T[B])$ is $\le 2$, so its $B_v$ has $\lvert B_v\rvert \le 2$ and thus a dominating vertex; hence `R_min_inB` (and `Exist-CL`) holds unconditionally! (This also proves $\lvert \mathrm{SrcSCC}(T[B])\rvert \ge 7$ is necessary for any counterexample to `R_min_inB` or `Exist-CL`.)
4. **(c) Necessary Obstructions for Failing $v \in B$:** If $v \in B$ fails `Exist-CL`, then:
   - Every $g \in G_v$ satisfies $w(N^+_{G_v}[g]) < W/2$ (so $T[G_v]$ has no vertex of internal closed out-weight $\ge W/2$).
   - Partitioning $G_v = \bigsqcup_{z \in K_v} A_z$ by a chosen killer $z \in K_v = \mathrm{King}(H_v) \subseteq B_v$, every $b \in B_v$ beats $\bigcup_{z \in N^+_{B_v}[b] \cap K_v} A_z$. Averaging over $z \in K_v$ with weight $w(A_z)$ yields $\exists z^* \in K_v$ with $w(N^+_T(z^*) \cap G_v) > \frac{1}{2}w(G_v)$.
   - For every $z \in K_v$ killing at least one $g \in G_v$, $R(v, z) = H_v \cap N^-_T(z)$ has strictly positive weight $w(R(v, z)) > 0$ (since $w(N^+_T[v]) + w(N^+_T[z]) < W$) and beats every $g \in A_z$.

---

### (c) Empirical Search Evidence (Target 1 — Not Proof)
- **Additional Pivot Rules Refuted by SA at $n = 7$ (`probe_t1_rules_and_p11.cpp`):** `min |N^+(v)|` (`0.38462`), `max |N^+(v)|` (`0.39130`), `max cov in B` (`0.40476`), and `min cov in G` (`0.40000`) all fail on 7-vertex strict tournaments.
- **Surviving Pivot Subsets & `Exist-CL`:**
  - `Source-SCC(T[B])` ($\exists v \in \mathrm{SrcSCC}(T[B])$) and `King(T[B])` ($\exists v \in \mathrm{King}(T[B])$) had **0 failures** across all SA runs ($n = 7, 10, 14, 20$) and succeed on $T^{\mathrm{R1}}_{26}$, $T^{\mathrm{Rin}}_5$, and $T^{\mathrm{RminB}}_{13}$.
  - Smooth pair-counting SA on `Exist-CL` ($n = 15 \dots 42$, free-$S$ $P_7 + m B$, locked-$P_7$ & $P_{11}$) found **0 counterexamples** (always $\ge 4$ succeeding pivots on free weights, $\ge 3$ in $B$ on free-$S$ $P_7 + m B$).
  - Exhaustive backtracking on $G = P_7$ ($w \equiv 1$) showed: **0 solutions** on $B = P_7$ ($m = 7$) kill all of $B$; every valid 3-cycle of killers on $P_7$ kills at most 1 valid $S_v$, so **0 cycles of 3-cycles** ($C_L[C_3]$) exist on $P_7$.
  - **Open Frontier:** Proving or refuting `Exist-CL` (and `King(T[B])` / `Source-SCC(T[B])`) for general weighted tournaments with $\lvert \mathrm{SrcSCC}(T[B])\rvert \ge 7$ (and $p \ge 11$ cores where 3-cycle slack $(p-5)/2 \ge 3$).

---

## Target 2: Universal Direct Integral SQK Minimum-Counterexample Reductions

Throughout Target 2, let $D$ be a finite loopless source-free digraph on $n = \lvert V(D)\rvert$ vertices (**arbitrary digons and arbitrary sinks allowed**). A *minimum-$(\lvert V\rvert, \lvert A\rvert)$ counterexample to Full Integral SQK* is a source-free digraph $D$ with no QK of size $\le \lfloor n/2\rfloor$ such that every loopless source-free digraph $D'$ with $\lvert V(D')\rvert < n$, or with $\lvert V(D')\rvert = n$ and $\lvert A(D')\rvert < \lvert A(D)\rvert$, has a QK of size $\le \lfloor \lvert V(D')\rvert/2\rfloor$.

### (a) PROVED Theorems (Target 2 — All Arbitrary Digons & Arbitrary Sinks)

#### Lemma 2.0 (Universal Covered-Source Half-Completion)
Assume Full Integral SQK holds for all loopless source-free digraphs on $\le m$ vertices. Then for EVERY loopless digraph $H$ on $m \ge 0$ vertices (arbitrary digons, sinks, and sources allowed), there exists an independent set $Q \subseteq V(H)$ such that:
1. $V(H) \setminus \mathrm{Src}(H) \subseteq N^{+,2}_H[Q]$, and
2. $\lvert Q\rvert \le \lfloor m/2\rfloor$.

*Proof:* Induct on $m$. Base $m = 0$: $Q = \emptyset$.
- If $\mathrm{Src}(H) = \emptyset$: $H$ is source-free, so SQK gives a QK $Q$ of $H$ with $\lvert Q\rvert \le \lfloor m/2\rfloor$.
- If $\exists s \in \mathrm{Src}(H)$ with $d^+_H(s) = 0$: apply IH to $H - \{s\}$ (size $m - 1$, $\mathrm{Src}(H - \{s\}) = \mathrm{Src}(H) \setminus \{s\}$); $\lvert Q\rvert \le \lfloor (m-1)/2\rfloor \le \lfloor m/2\rfloor$.
- Otherwise pick $s \in \mathrm{Src}(H)$ with $d^+_H(s) \ge 1$, and set $H' = H - N^+_H[s]$ ($\lvert V(H')\rvert \le m - 2$). By IH on $H'$, obtain an independent $Q' \subseteq V(H')$ of size $\le \lfloor (m-2)/2\rfloor = \lfloor m/2\rfloor - 1$ covering $V(H') \setminus \mathrm{Src}(H')$. Set $Q = Q' \cup \{s\}$. Since $Q' \cap N^+_H[s] = \emptyset$ and $d^-_H(s) = 0$, $Q$ is independent in $H$; $\lvert Q\rvert \le \lfloor m/2\rfloor$; $N^+_H[s]$ is 1-reached by $s$; every $x \in \mathrm{Src}(H') \setminus \mathrm{Src}(H)$ has an in-neighbor in $N^+_H(s)$ so is 2-reached by $s$; and $V(H') \setminus \mathrm{Src}(H')$ is 2-reached by $Q'$. $\blacksquare$

#### Theorem 2.1 (Universal Transitive-Out Arc Deletion for Direct Integral SQK)
Let $D$ be a finite loopless source-free digraph (arbitrary digons & sinks) with an arc $u \to v \in A(D)$ satisfying $d^-_D(v) \ge 2$ and $N^+_D(v) \subseteq N^+_D[u]$. Let $D' = D - (u \to v)$. Then $D'$ is source-free, and for EVERY QK $Q'$ of $D'$,
$$Q = \begin{cases} Q' \setminus \{v\} & \text{if } \{u, v\} \subseteq Q', \\ Q' & \text{otherwise} \end{cases}$$
is a QK of $D$ with $\lvert Q\rvert \le \lvert Q'\rvert$. Hence **no minimum-$(\lvert V\rvert, \lvert A\rvert)$ counterexample to Full Integral SQK has a transitive-out arc $u \to v$ with $d^-_D(v) \ge 2$ and $N^+_D(v) \subseteq N^+_D[u]$**.

*Proof:* $d^-_{D'}(v) = d^-_D(v) - 1 \ge 1$, so $D'$ is source-free. The only arc in $A(D) \setminus A(D')$ is $u \to v$; if $\{u, v\} \not\subseteq Q'$ (which holds automatically if the reverse arc $v \to u \in A(D')$ exists), then $Q = Q'$ remains independent and 2-reaches $V(D)$ in $D$. If $\{u, v\} \subseteq Q'$, then $Q = Q' \setminus \{v\}$ is independent in $D$, retains $u$, reaches $v$ in 1 step ($u \to v$), reaches every $x \in N^+_{D'}(v) = N^+_D(v) \subseteq N^+_D[u]$ in $\le 1$ step from $u$, and reaches every $x \in N^{+,2}_{D'}(v)$ (via $v \to y \to x$ with $y \in N^+_D[u]$) in $\le 2$ steps from $u$. Clearly $\lvert Q\rvert \le \lvert Q'\rvert$. $\blacksquare$

*Corollary 2.1a (Closed-In-Dominated Vertex Elimination):* No minimum-$(\lvert V\rvert, \lvert A\rvert)$ counterexample to Full Integral SQK has distinct vertices $u, v$ with $N^+_D(v) \subseteq N^+_D[u]$ and $N^-_D[u] \subseteq N^-_D[v]$. (Since $u \to v$ is forced, $d^-_D(v) \ge 2$ is killed by Thm 2.1, while $d^-_D(v) = 1$ forces $N^-_D(u) = \{v\}$, a source-component digon killed by Thm 2.2 below.)

#### Theorem 2.2 (Complete Zero-Digons Reduction for Direct Integral SQK)
Every minimum-$(\lvert V\rvert, \lvert A\rvert)$ counterexample $D$ to Full Integral SQK is **oriented** (zero digons).

*Proof:* Suppose $u \leftrightarrow v$ is a digon in $D$.
- If $d^-_D(v) \ge 2$ (or symmetrically $d^-_D(u) \ge 2$): $D' = D - (u \to v)$ is source-free with $\lvert A(D')\rvert = \lvert A(D)\rvert - 1$, so $D'$ has a QK $Q'$ of size $\le \lfloor n/2\rfloor$. Since $v \to u \in A(D')$, $\{u, v\} \not\subseteq Q'$, so $Q'$ is already a QK of $D$.
- If $d^-_D(u) = d^-_D(v) = 1$ (so $N^-_D(u) = \{v\}$ and $N^-_D(v) = \{u\}$): set $H = D - N^+_D[u]$ ($\lvert V(H)\rvert \le n - 2$ since $\{u, v\} \subseteq N^+_D[u]$). Apply Lemma 2.0 to $H$ to obtain an independent $Q_H \subseteq V(H)$ of size $\le \lfloor (n-2)/2\rfloor = \lfloor n/2\rfloor - 1$ covering $V(H) \setminus \mathrm{Src}(H)$. Then $Q = Q_H \cup \{u\}$ is independent (no arcs from $u$ to $H$, and $N^-_D(u) = \{v\} \notin H$), 2-reaches $N^+_D[u]$, $\mathrm{Src}(H)$ (whose in-neighbors lie in $N^+_D(u)$), and $V(H) \setminus \mathrm{Src}(H)$, with $\lvert Q\rvert \le \lfloor n/2\rfloor$. $\blacksquare$

#### Theorem 2.3 (3-Cycle Fan Reduction for Direct Integral SQK, Arbitrary Digons & Sinks)
Let $D$ be a minimum-$(\lvert V\rvert, \lvert A\rvert)$ counterexample to Full Integral SQK. Suppose $v \in V(D)$ has $N^+_D(v) = \{w\}$ and $N^-_D(v) \subseteq N^+_D(w)$.
1. **Case B ($d^-_D(w) = 1$, ALL $n$ even & odd):** Impossible! Set $H = D - (\{v\} \cup N^+_D[w])$. Since $d^-_D(v) \ge 1$ and $N^-_D(v) \subseteq N^+_D(w)$, $\lvert \{v\} \cup N^+_D[w]\rvert \ge 3$, so $\lvert V(H)\rvert \le n - 3$. By Lemma 2.0 on $H$, obtain $Q_H \subseteq V(H)$ of size $\le \lfloor (n-3)/2\rfloor \le \lfloor n/2\rfloor - 1$ covering $V(H) \setminus \mathrm{Src}(H)$. Then $Q = Q_H \cup \{w\}$ is independent ($N^-_D(w) = \{v\} \notin H$ and $N^+_D[w] \cap H = \emptyset$), 2-reaches $v$ (via $w \to u \to v$ for any $u \in N^-_D(v)$) and $\mathrm{Src}(H)$ (whose in-neighbors in $D$ lie in $N^+_D(w)$, as $N^+_D(v) = \{w\} \notin H$), and has $\lvert Q\rvert \le \lfloor n/2\rfloor$.
2. **Case A ($d^-_D(w) \ge 2$, ALL EVEN $n$):** Impossible! $D' = D - \{v\}$ is source-free on $n - 1$ (odd) vertices, so $D'$ has a QK $Q'$ of size $\le \lfloor (n-1)/2\rfloor = n/2 - 1$. If $v \in N^{+,2}_D[Q']$ (in particular whenever $w \in Q'$), $Q = Q'$ works; otherwise $N^-_D(v) \cap Q' = \emptyset$ and $w \notin Q'$, so $Q = Q' \cup \{v\}$ is an independent QK of $D$ of size $\le (n/2 - 1) + 1 = n/2 = \lfloor n/2\rfloor$. $\blacksquare$

*(Note: Case A for odd $n$ hits the exact parity-1 ceiling $\lfloor (n-1)/2\rfloor + 1 = \lfloor n/2\rfloor + 1$ when $Q'$ has size $(n-1)/2$, $w \notin Q'$, and $v \notin N^{+,2}_D[Q']$.)*

#### Theorem 2.4 (1-Cut-Vertex / 2-Vertex-Connectedness Reduction for Direct Integral SQK)
Let $D = D_1 \cup_c D_2$ be a minimum-$(\lvert V\rvert, \lvert A\rvert)$ counterexample to Full Integral SQK ($V(D_1) \cap V(D_2) = \{c\}$, $n_1 = \lvert V(D_1)\rvert \ge 2$, $n_2 = \lvert V(D_2)\rvert \ge 2$, $n = n_1 + n_2 - 1$, no arcs between $D_1 - \{c\}$ and $D_2 - \{c\}$). By Theorem 2.2, $D$ is oriented, and WLOG $D_1$ is source-free ($d^-_{D_1}(c) \ge 1$, so $n_1 \ge 3$).
1. **Unconditional Closures (ALL parities of $(n_1, n_2)$):**
   - **Distance 1 on either side:** If $D_1$ has a small QK $Q_1$ ($\lvert Q_1\rvert \le \lfloor n_1/2\rfloor$) with $c \in N^+_{D_1}(Q_1)$, apply Lemma 2.0 to $H_2 = D_2 - \{c\}$ (size $n_2 - 1$) to get $Q_2 \subseteq D_2 - \{c\}$ ($\lvert Q_2\rvert \le \lfloor (n_2-1)/2\rfloor$). Then $Q = Q_1 \cup Q_2$ is independent ($c \notin Q_1 \cup Q_2$), covers $\mathrm{Src}(H_2) \subseteq N^+_{D_2}(c)$ in 2 steps via $Q_1 \to c \to \mathrm{Src}(H_2)$, and has $\lvert Q\rvert \le \lfloor n_1/2\rfloor + \lfloor (n_2-1)/2\rfloor \le \lfloor (n_1+n_2-1)/2\rfloor = \lfloor n/2\rfloor$. (Symmetric if $D_2$ is source-free with $c \in N^+_{D_2}(Q_2)$.)
   - **Distance 0 with $d^-_{D_2}(c) = 0$:** If $c \in Q_1$ and $d^-_{D_2}(c) = 0$, apply Lemma 2.0 to $H_2 = D_2 - N^+_{D_2}[c]$ (size $\le n_2 - 1$); $Q_2$ has no arcs to/from $c$, so $Q = Q_1 \cup Q_2$ is independent, covers $D$, and has size $\le \lfloor n_1/2\rfloor + \lfloor (n_2-1)/2\rfloor \le \lfloor n/2\rfloor$.
   - **Distance $(0, 0)$:** If $D_2$ is source-free and $c \in Q_1 \cap Q_2$, then $Q = Q_1 \cup Q_2$ is independent, covers $D$, and has size $\lvert Q_1\rvert + \lvert Q_2\rvert - 1 \le \lfloor n_1/2\rfloor + \lfloor n_2/2\rfloor - 1 \le \lfloor n/2\rfloor$.
   - **Distance $(2, 2)$ (including even-even!):** If $D_2$ is source-free ($n_2 \ge 3$ since $D$ is oriented) and $c$ is at distance 2 from $Q_1, Q_2$:
     - If $n_1$ is odd or $n_2$ is odd: $Q = Q_1 \cup Q_2$ has size $\le \lfloor n_1/2\rfloor + \lfloor n_2/2\rfloor \le \lfloor n/2\rfloor$.
     - If BOTH $n_1, n_2$ are even ($n$ odd): since $n_2 \ge 3$, $D_1^+ = D_1 \cup \{c \to x_1\}$ has $n_1 + 1 < n$ vertices and is source-free, so $D_1^+$ has a QK $Q^+$ of size $\le \lfloor (n_1+1)/2\rfloor = n_1/2$. If $x_1 \in Q^+$, then $Q_1' = Q^+ \setminus \{x_1\}$ is a QK of $D_1$ with $c \notin Q_1'$ and $\lvert Q_1'\rvert \le n_1/2 - 1$, so $Q_1' \cup Q_2$ has size $\le (n_1/2 - 1) + n_2/2 = \lfloor n/2\rfloor$! If $x_1 \notin Q^+$, then $Q_1' = Q^+$ is a QK of $D_1$ of size $\le n_1/2$ with $c \in N^+_{D_1}[Q_1']$ (dist 0 or 1, reducing to Distance 1 or $(0, 2)$).
   - **Distance $(0, 2)$ Half-Completion:** If $c \in Q_1$ and Lemma 2.0 on $H_2 = D_2 - N^+_{D_2}[c]$ yields $Q_2^*$ avoiding $N^-_{D_2}(c)$, then $Q_1 \cup Q_2^*$ succeeds ($\le \lfloor n/2\rfloor$); if Lemma 2.0 on $D_2 - \{c\}$ yields $Q_2^\dagger$ hitting $N^-_{D_2}(c)$, then $Q_2^\dagger$ is a QK of $D_2$ with $c$ at distance 1, reducing to Distance 1!
2. **Exact $T_{01}$-SQK Boundary & Corollary (2-Vertex-Connectedness):** The ONLY unclosed subcases of a 1-cut-vertex split $D = D_1 \cup_c D_2$ require one side ($D_1$ when $d^-_{D_2}(c) = 0$, or $D_2$ in $(0, 2)$) to be a **counterexample to One-Target $T_{01}$-SQK** at $c$ (every QK of size $\le \lfloor n_i/2\rfloor$ puts $c$ at distance exactly 2). Conversely, attaching a star of $k > n_1$ sinks to $c$ shows that universal 1-cut-vertex elimination implies $T_{01}$-SQK. Thus: **conditional on $T_{01}$-SQK for $< n$ vertices (or unconditionally inside any hereditary class where $T_{01}$-SQK holds), every minimum-$(\lvert V\rvert, \lvert A\rvert)$ counterexample to Full Integral SQK is 2-vertex-connected.** $\blacksquare$

---

### (b) Exact Verification Receipts (`verify_all.py`)
Running `python3 -u scratch/sqk-lane-existcl-tourn-and-integral-mince/verify_all.py` exits with code 0 and verifies in exact integer / `Fraction` arithmetic:
- **Suite 1:** $T^{\mathrm{Rin}}_5$ (`2/5`, $w > 0$: `7/17`), infinite family $T^{\mathrm{Rin}}_{2m+3}$ ($m \in \{1, 2, 3, 5, 10\}$, exact `(m+1)/(3m+2)` and $w > 0$), and 3,200/3,200 weighted 4-tournaments (all 64 labeled 4-tournaments $\times$ 50 weightings) confirming $n = 5$ is the exact minimum.
- **Suite 2:** $T^{\mathrm{RminB}}_{13}$ (`16/41 < 1/2`, $w > 0$: `1606/4113 < 1/2`, `King(T[B]) = 37/41`, `Exist-CL = 37/41`), plus 426 Source-in-$B_v$ pivots and 7 zero-coverage pivots across 200 random weighted tournaments and semicomplete digraphs with digons (Theorem 1.3).
- **Suite 3:** Lemma 2.0 (200/200), Theorem 2.1 (1,213/1,213 exact QK lifts across 150 digraphs), Theorem 2.2 (75 digon-arc deletions + 75 source-digon peels), Theorem 2.3 (55 Case-A even-$n$ + 12 Case-B all-$n$ lifts), and Theorem 2.4 (300/300 1-cut-vertex lifts across all 4 parity pairs `(0,0)=77, (0,1)=78, (1,0)=71, (1,1)=74`, arbitrary digons & sinks).
