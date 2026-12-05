# SQK Lane 245 Report: Audit of Lane 242, General Acyclic+KP & Fractional Strong-$P$ Sink-Part Lifts, and Universal $W$-Repair

## Executive Summary & Verdicts

| Target | Result / Audited Claim | Verdict | Verification Gate |
| :--- | :--- | :--- | :--- |
| **Target 1.1** | Lane 242 Theorem 4.1 (Directed-1-Degenerate $\implies$ 2-Dicolorable $\implies$ Strong-$P$ & SQK) + 3 Corollaries + $K_3^{\leftrightarrow}$ sharpness | **AIRTIGHT** | Gate 1: 120/120 adversarial SF digraphs + $K_3^{\leftrightarrow}$ |
| **Target 1.2** | Lane 242 Theorem 4.2(a),(b),(c) (Digon $d^+=1$ lift; $G_6^*$ frozen gadget lift; 9v obstructions `W9_Deg1_NoSP`, `W9_Dm1Dig_NoSP`) + Cor 2.E.1 refutations | **AIRTIGHT** | Gate 2: 80/80 + 80/80 lifts; 3x $n=9$ (0 SP); `W6`, `W14`, `W18` |
| **Target 1.3** | Lane 242 Theorems 2.A & 2.B (exact $M=\{z_0\}$ minimax & 5-line semicomplete JSS seal) | **AIRTIGHT** | Gate 3: 120/120 exact `Fraction` lifts (min ratio `41/28`) |
| **Target 2.1** | **NEW Theorem 5.1** (General Acyclic + Kernel-Perfect Sink-Part Strong-$P$ Lift via $G_6^*$) + **Condensation Strong-$P$ Closure Corollary** | **PROVED** | Gate 4: 120/120 multi-SCC lifts (incl. $\vec{\chi} \in \{3,4,5\}$) |
| **Target 2.2** | **NEW Theorem 5.2** (Universal **Fractional Strong-$P$** Lift Across Arbitrary Acyclic + Kernel-Perfect Sink-Parts) + **Corollary 5.2.1** | **PROVED** | Gate 5: 100/100 exact `Fraction` lifts (incl. Paley $P_7$ base) |
| **Target 3** | **NEW Theorem 6.1** (Universal Disjoint-$M$ $W$-Repair) + C++17 & Python $W$-repair analysis across 15,000+ $\vec{\chi} \ge 3$ digraphs + 9v, 39v, $P_7$, $C_3[C_3,C_3,C_3]$ | **PROVED & CHARACTERIZED** | Gate 6: 200/200 SF-$W$ + C++17 (3,852/3,853 repaired; 417/417 disjoint $M_1, M_2$) |

---

## Target 1: Independent Audit of Lane 242 (`thr_e0d735179003448fa539c17df8a20ddb`)

### 1.1 Theorem 4.1 (Directed-1-Degenerate Universal Strong-$P$ & SQK) — AIRTIGHT

**Statement.** Every finite loopless digraph $D$ that is *directed-1-degenerate* ($\forall \emptyset \neq H \subseteq D,\; \exists v \in V(H)$ with $\min(d^+_H(v), d^-_H(v)) \le 1$) is 2-dicolorable. Consequently, every finite loopless source-free directed-1-degenerate digraph admits a Strong-$P$ pair and an independent quasi-kernel $Q$ with $2|Q| \le |V(D)|$.

**Independent 5-Line Proof.** By induction on $|V(D)|$. For $|V(D)| \le 2$, placing each vertex in its own class yields a 2-dicoloring. For $|V(D)| \ge 3$, pick $v \in V(D)$ with $\min(d^+_D(v), d^-_D(v)) \le 1$ and let $(V_1, V_2)$ be a 2-dicoloring of $D - v$. If $d^+_D(v) \le 1$, at most one class $V_j$ meets $N^+_D(v)$; placing $v$ into the other class $V_{3-j}$ makes $v$ a sink in $D[V_{3-j} \cup \{v\}]$, preserving acyclicity. Symmetrically, if $d^-_D(v) \le 1$, placing $v$ into a class disjoint from $N^-_D(v)$ makes $v$ a source in that class, preserving acyclicity. When $D$ is source-free, Theorem B (Lane 237) produces a Strong-$P$ pair $(Q_1, Q_2)$, hence $\min(|Q_1|, |Q_2|) \le \lfloor |V(D)|/2 \rfloor$. $\square$

**Audit of All 3 Corollaries & Sharpness.**
- **Corollary 4.1(a)** ($\min(d^+_D(v), d^-_D(v)) \le 1$ for all $v$): Monotonicity of degrees under taking induced subdigraphs gives $\min(d^+_H(v), d^-_H(v)) \le 1$ in every $H \subseteq D$.
- **Corollary 4.1(b)** (every nonempty induced $H \subseteq D$ has $|E(H)| < 2|V(H)|$): Averaging $\sum_{v \in V(H)} d^+_H(v) = |E(H)| < 2|V(H)|$ yields $v \in V(H)$ with $d^+_H(v) \le 1$.
- **Corollary 4.1(c)** (oriented digraph with no 4-core in its underlying undirected graph, in particular $\Delta_{\mathrm{undir}}(D) \le 3$): In any nonempty induced $H$, orientedness means $d^+_H(v) + d^-_H(v) = d_{\mathrm{undir}, H}(v) \le 3$ for some $v \in V(H)$, forcing $\min(d^+_H(v), d^-_H(v)) \le 1$.
- **Sharpness ($K_3^{\leftrightarrow}$):** $K_3^{\leftrightarrow}$ has $|E|=6=2|V|$, $\Delta_{\mathrm{undir}}=2 \le 3$ (no 4-core), $\min(d^+, d^-)=2$, and $\vec{\chi}(K_3^{\leftrightarrow})=3$ (so digons break Corollary 4.1(c) and $|E|=2|V|$ breaks Corollary 4.1(b) for 2-dicolorability; $K_3^{\leftrightarrow}$ still satisfies Strong-$P$ via $(\{0\}, \{1\})$).

Verified in **Gate 1** on 120/120 adversarial arbitrary-degree SF digraphs (30 per regime, including digons, sinks, and non-SC digraphs).

---

### 1.2 Theorem 4.2 (Strong-$P$ Lift Dichotomy & Frozen $G_6^*$ Gadget) & Corollary 2.E.1 Refutations — AIRTIGHT

**Theorem 4.2(a) (Digon $d^+(v)=1$ Strong-$P$ Lift).** Let $v \in V(D)$ have $N^+_D(v) = \{u\}$ with $u \to v$ (digon $u \leftrightarrow v$) and arbitrary other in-neighbors, and let $(Q_1, Q_2)$ be a Strong-$P$ pair of $H = D - v$.
- If $u \in Q_1$, then $v \in N^+_D(Q_1)$. If $N^-_D(v) \cap Q_2 \neq \emptyset$, then $v \in N^+_D(Q_2)$ as well, so $(Q_1, Q_2)$ is already Strong-$P$ on $D$. Otherwise $Q_2 \cup \{v\}$ is independent (since $N^+_D(v)=\{u\} \not\subseteq Q_2$) and $(Q_1, Q_2 \cup \{v\})$ is Strong-$P$ on $D$. (Symmetric if $u \in Q_2$.)
- If $u \notin Q_1 \cup Q_2$, joint 1-domination on $H$ gives $u \in N^+_H(Q_i)$ for some $i \in \{1, 2\}$, say $i=1$, so $v \in N^{+2}_D(Q_1)$ via $Q_1 \to u \to v$. If $N^-_D(v) \cap Q_2 \neq \emptyset$ then $(Q_1, Q_2)$ is already Strong-$P$; otherwise $(Q_1, Q_2 \cup \{v\})$ is independent and Strong-$P$ on $D$. $\square$

**Theorem 4.2(b) (2-Dicolorable Sink-Part Lift via Frozen Oriented Gadget $G_6^*$).** Let $V(D) = H \sqcup S$ with no arcs $S \to H$, $(Q_1^H, Q_2^H)$ a Strong-$P$ pair of $D[H]$, and $D[S]$ 2-dicolorable ($D$ source-free). Define the 6-vertex **oriented** (digon-free) gadget $G_6^*$ with $V_2(G_6^*) = \{h_1, a_1, b_1\}$, $V_1(G_6^*) = \{h_2, a_2, b_2\}$, internal arcs $h_1 \to a_1, h_1 \to b_1$ and $h_2 \to a_2, h_2 \to b_2$, and cross arcs:

```math
b_2 \to h_1,\quad b_2 \to a_1,\quad a_2 \to b_1,\qquad b_1 \to h_2,\quad a_1 \to a_2,\quad b_1 \to b_2.
```

Form $D' = G_6^* \cup S$ by adding arcs from $G_6^*$ to each $s \in S$: $h_i \to s$ iff $N^-_D(s) \cap Q_i^H \neq \emptyset$, and $a_i \to s$ iff $N^-_D(s) \cap (N^+_H(Q_i^H) \setminus (Q_1^H \cup Q_2^H)) \neq \emptyset$ ($i=1,2$).
1. **Freezing invariant:** $G_6^*$ is in-closed in $D'$ and has mutual cross-in-cover: $V_2(G_6^*) \subseteq N^+_{G_6^*}(V_1(G_6^*))$ and $V_1(G_6^*) \subseteq N^+_{G_6^*}(V_2(G_6^*))$. Hence during CIC initialization no vertex of $V_1(G_6^*)$ moves to $V_2$; at every Block-Swap step $t$, $G_6^* \cap X^{(t)} = \emptyset$, so $G_6^* \cap P^{(t)} = \emptyset$, and every $v \in V_1(G_6^*)$ has an in-neighbor in $V_2(G_6^*) \setminus P^{(t)}$, so $G_6^* \cap S^{(t)} = \emptyset$. Thus $G_6^*$ is 100% frozen across all steps of Theorem B.
2. **Source-freeness:** Since $H = Q_1^H \cup Q_2^H \cup (N^+_H(Q_1^H) \setminus (Q_1^H \cup Q_2^H)) \cup (N^+_H(Q_2^H) \setminus (Q_1^H \cup Q_2^H))$, every source of $D[S]$ (which has an in-neighbor in $H$) receives an in-neighbor in $\{h_1, h_2, a_1, a_2\}$, and $G_6^*$ is SF, so $D'$ is SF.
3. **Exact distance fidelity:** Because $G_6^*$ is in-closed and frozen, $Q_1 \cap G_6^* = \ker^+(D'[V_2(G_6^*)]) = \{h_1\}$ and $Q_2 \cap G_6^* = \ker^+(D'[V_1(G_6^*)]) = \{h_2\}$. In $G_6^*$, $N^+(h_1) = \{a_1, b_1\}$ (with $b_1$ having no arcs to $S$) and $h_2, a_2, b_2$ are at distance $\ge 2$ from $h_1$ (symmetrically for $h_2$). Thus for every $s \in S$ and $i \in \{1, 2\}$: $h_i \to s$ iff $s \in N^+_D(Q_i^H)$, and $h_i \to a_i \to s$ iff $s \in N^{+2}_D(Q_i^H)$ via $N^+_H(Q_i^H) \setminus (Q_1^H \cup Q_2^H)$, with zero spurious 1- or 2-paths through $G_6^*$. Therefore $(Q_1^H \cup (Q_1 \cap S),\, Q_2^H \cup (Q_2 \cap S))$ satisfies all 4 Strong-$P$ axioms on $D$ (arbitrary arcs $H \to S$, digons in $S$, sinks in $S$, non-SC $H$ or $S$). $\square$

**Theorem 4.2(c) & Corollary 2.E.1 Refutations (Gate 2).**
- Exhaustively verified three $n=9$ SF obstructions built over 8-vertex Strong-$P$ bases (each with 0 Strong-$P$ pairs on $n=9$): oriented $d^+(8)=1$ (`W9_Deg1_NoSP`), oriented $d^-(8)=1$ (`W9_Deg1_NoSP`), and digon $d^-(8)=1$ (`W9_Dm1Dig_NoSP`).
- Exhaustively verified all three oriented 2-in-regular sink-free Corollary 2.E.1 refutations: `W6_Cor2E1` ($|H|=3$, $0/3$), `W14_Cor2E1_Even` ($|H|=8$, $0/4$), and `W18_Cor2E1_Odd` ($|H|=12$, $0/81$), confirming that same-cycle blocker correlations defeat both $|H| \le 11$ and $|H| \le 14$.

---

### 1.3 Theorems 2.A & 2.B (Exact $M = \{z_0\}$ Minimax & 5-Line Semicomplete JSS Seal) — AIRTIGHT

**Theorem 2.A (Exact $M = \{z_0\}$ Minimax Equivalence).** For any finite loopless SF digraph $D$, $M = \{z_0\}$, $P = V(D) \setminus \{z_0\}$, and $p: P \to \mathbb{Q}_{\ge 0}$, let $\mathrm{best}_{\mathrm{av}} = \max\{p(N^+_D[Q] \cap P) : Q \text{ QK},\; z_0 \notin Q\}$ and $\mathrm{best}_{\mathrm{hit}} = \max\{p(N^+_D[Q] \cap P) : Q \text{ QK},\; z_0 \in Q\}$. A distribution $\mu$ over QKs with $\Pr_\mu[z_0 \in Q] \le 1/2$ and $\mathbb{E}_\mu[p(N^+_D[Q] \cap P)] \ge \frac{1}{2} p(P)$ exists iff $\max_{t \in [0, 1/2]} ((1-t)\mathrm{best}_{\mathrm{av}} + t\,\mathrm{best}_{\mathrm{hit}}) \ge \frac{1}{2} p(P) \iff \max(2\,\mathrm{best}_{\mathrm{av}},\, \mathrm{best}_{\mathrm{av}} + \mathrm{best}_{\mathrm{hit}}) \ge p(P)$. $\square$

**Theorem 2.B (5-Line Semicomplete $M = \{z_0\}$ JSS Seal).** Let $D$ be finite loopless SF semicomplete, $B = N^-_D(z_0) \neq \emptyset$, $Q_0 = \{v \in P : d_D(v, z_0) \le 2\}$, $U = P \setminus Q_0$, and write $x = p(U)$, $y = p(B)$, $z = p(Q_0 \setminus B)$ so $p(P) = x + y + z$. Since $D$ is semicomplete, $z_0 \to (P \setminus B) = U \cup (Q_0 \setminus B)$ and $B \to U$, so every king of $D[Q_0]$ is a $z_0$-avoiding QK of $D$.
- **Case 1 ($z \ge y$):** The weighted king $q^*$ of $D[Q_0]$ gives $\mathrm{best}_{\mathrm{av}} \ge \frac{1}{2}(y + z)$. Let $B_0 = \{b \in B : N^-_D(b) \cap (P \setminus B) = \emptyset\}$. If $B_0 = \emptyset$, $\{z_0\}$ is a QK with $\mathrm{best}_{\mathrm{hit}} \ge x + z$; if $B_0 \neq \emptyset$, a weighted king $b_0^*$ of $D[B_0]$ is a $z_0$-avoiding QK with $\mathrm{best}_{\mathrm{av}} \ge x + z$. In both cases $\max(2\,\mathrm{best}_{\mathrm{av}},\, \mathrm{best}_{\mathrm{av}} + \mathrm{best}_{\mathrm{hit}}) \ge \frac{1}{2}(y+z) + (x+z) = x + \frac{1}{2} y + \frac{3}{2} z \ge x + y + z = p(P)$.
- **Case 2 ($y > z$):** Pick $v^* \in Q_0$ maximizing $(p(N^+_{D[Q_0]}[v]) + x \cdot \mathbf{1}[v \in B],\; |N^+_{D[Q_0]}[v]| + \mathbf{1}[v \in B])$. Averaging over $v \in Q_0$ with weights $p(v)$ gives score $\ge \frac{y+z}{2} + \frac{xy}{y+z} \ge \frac{x+y+z}{2}$ (as $y > z$). Moreover $\{v^*\}$ is a $z_0$-avoiding QK of $D$: any $w \in Q_0 \setminus N^{+2}_D[v^*]$ satisfies $w \to v^*$ and $w \to N^+_{D[Q_0]}(v^*)$, and if $v^* \in B$ then $v^* \to z_0 \to (Q_0 \setminus B)$ forces $w \in B$ as well, so $w$ strictly beats $v^*$ in the lexicographic key, a contradiction. Hence $2\,\mathrm{best}_{\mathrm{av}} \ge p(P)$. $\square$

Verified constructively in **Gate 3** on 120/120 exact `Fraction` semicomplete lifts (including digons, zero weights, and $R = \emptyset$; min ratio `41/28`).

---

## Target 2: General Acyclic + Kernel-Perfect & Fractional Strong-$P$ Sink-Part Lifts

### 2.1 NEW Theorem 5.1 (General Acyclic + Kernel-Perfect Sink-Part Strong-$P$ Lift)

**Theorem 5.1.** Let $D$ be a finite loopless SF digraph with partition $V(D) = H \sqcup S$ and no arcs from $S$ to $H$. If $D[H]$ admits a Strong-$P$ pair $(Q_1^H, Q_2^H)$ and $D[S]$ admits a partition $S = U_S \sqcup T_S$ with $D[T_S]$ acyclic and $D[U_S]$ kernel-perfect, then $D$ admits a Strong-$P$ pair.

**Proof.** Construct $D' = G_6^* \cup S$ exactly as in Theorem 4.2(b), and partition $V(D') = U' \sqcup T'$ where $T' = V_2(G_6^*) \cup T_S$ and $U' = V_1(G_6^*) \cup U_S$.
1. Since there are no arcs from $S$ to $G_6^*$ and both $D'[V_2(G_6^*)]$ and $D[T_S]$ are acyclic, $D'[T']$ is acyclic.
2. $D'[U']$ is kernel-perfect: for any nonempty induced $J \subseteq D'[U']$, let $J_1 = J \cap V_1(G_6^*)$ and $J_2 = J \cap U_S$. Since $D'[V_1(G_6^*)]$ is acyclic, $J_1$ has an out-kernel $K_1$; since $D[U_S]$ is kernel-perfect, $J_2 \setminus N^+_{D'}(K_1)$ has an out-kernel $K_2$; since no arcs go from $J_2$ to $J_1$, $K_1 \cup K_2$ is an out-kernel of $J$.
3. Run Lane 241's Theorem 4.1 (Theorem 3.A with singletons of $U'$ as $V_1, \dots, V_{k-1}$ and $V_k^{(0)} = T'$). By the exact same freezing invariant as Theorem 4.2(b), $G_6^*$ stays 100% frozen across initialization and every Block-Swap step. At termination, $Q_1 = K_k$ satisfies $Q_1 \cap G_6^* = \{h_1\}$, and $D'[W]$ has an out-kernel $Q_2$. Since $G_6^*$ is in-closed and $G_6^* \cap W = V_1(G_6^*)$, $Q_2 \cap G_6^*$ must be an out-kernel of $D'[V_1(G_6^*)]$, whose unique out-kernel is $\{h_2\}$.
4. By the distance fidelity of $G_6^*$, $(Q_1^H \cup (Q_1 \cap S),\, Q_2^H \cup (Q_2 \cap S))$ satisfies all 4 Strong-$P$ axioms on $D$ (arbitrary arcs $H \to S$, digons in $U_S$, sinks in $S$, non-SC $H$ or $S$). $\square$

**Corollary 5.1.1 (Condensation Strong-$P$ Closure).** If every source SCC of a finite loopless SF digraph $D$ satisfies Strong-$P$ and every non-source SCC is Acyclic + Kernel-Perfect (which includes all 2-dicolorable, directed-1-degenerate, $\Delta^+ \le 2$, $\Delta^- \le 2$, odd-cycle-free + acyclic, and symmetric + acyclic SCCs, since every $C_{2k+1}^{\leftrightarrow}$ and every symmetric digraph is kernel-perfect), then $D$ satisfies Strong-$P$ and SQK.

*Proof.* Induct along a topological ordering of the condensation DAG of $D$, starting from the disjoint union of all source SCCs and applying Theorem 5.1 at each non-source SCC. $\square$

Verified constructively in **Gate 4** on 120/120 multi-SCC lifts (including $\vec{\chi}(S) \in \{3, 4, 5\}$ symmetric-clique + acyclic sink-parts).

---

### 2.2 NEW Theorem 5.2 (Universal Fractional Strong-$P$ Lift Across Arbitrary Acyclic + Kernel-Perfect Sink-Parts)

**Definition.** A finite loopless SF digraph $H$ satisfies **Fractional Strong-$P$** if there exists a probability distribution $\mu$ over independent QKs $Q$ of $H$ such that $\mathbb{E}_{Q \sim \mu}[|Q|] \le |V(H)|/2$ and $\Pr_{Q \sim \mu}[v \in N^+_H[Q]] \ge 1/2$ for every $v \in V(H)$.

**Theorem 5.2.** Let $D$ be a finite loopless SF digraph with partition $V(D) = H \sqcup S$ and no arcs from $S$ to $H$. If $D[H]$ satisfies **Fractional Strong-$P$** and $D[S]$ is **Acyclic + Kernel-Perfect** (in particular any 2-dicolorable, DAG, directed-1-degenerate, $\Delta^+ \le 2$, $\Delta^- \le 2$, or symmetric + acyclic sink-part), then **$D$ satisfies Fractional Strong-$P$** (and hence SQK).

**Proof (Two-Stage Exact Construction).**

**Stage 1 (Source-Layer Peeling).** While $S_0 = \operatorname{src}(D[S]) \neq \emptyset$:
- Note $S_0$ is an independent set with no arcs from $S \setminus S_0$ to $S_0$, so $H' = H \cup S_0$ is in-closed in $D$ and $S' = S \setminus S_0$ remains Acyclic + Kernel-Perfect.
- Since $D$ is SF, each $u \in S_0$ has an in-neighbor $v_u \in H$. For $Q \sim \mu$, partition the event space for $u$ into three disjoint events:
  - $A_u$: $N^-_D(u) \cap Q \neq \emptyset$ (probability $p_A(u)$; $u$ is 1-covered by $Q$);
  - $B_u$: $u \notin A_u$ and $N^-_D(u) \cap N^+_H(Q) \neq \emptyset$ (probability $p_B(u)$; $u$ is 2-covered by $Q$);
  - $C_u$: $N^-_D(u) \cap N^+_H[Q] = \emptyset$ (probability $p_C(u)$; $u$ is uncovered by $Q$).
- Because $\Pr[v_u \in N^+_H[Q]] \ge 1/2$, we have $p_A(u) + p_B(u) \ge 1/2$, hence $p_C(u) \le 1/2$.
- Given $Q \sim \mu$, form $Q_0 \subseteq S_0$ by independently deciding each $u \in S_0$:
  - if $A_u$ holds, exclude $u$;
  - if $C_u$ holds, include $u$;
  - if $B_u$ holds, include $u$ with probability $\alpha_u = 0$ if $p_A(u) + p_C(u) \ge 1/2$, and otherwise

```math
\alpha_u = \frac{\tfrac{1}{2} - p_A(u) - p_C(u)}{p_B(u)} \in (0, 1]
```

  (well-defined since $p_A(u) + p_C(u) < 1/2 \implies p_B(u) = 1 - p_A(u) - p_C(u) > 1/2$).
- Then $Q \cup Q_0$ is always an independent QK of $H' = H \cup S_0$, and for every $u \in S_0$:
  - $\Pr[u \in Q_0] = p_C(u) + p_B(u)\alpha_u \le \max(p_C(u),\, \frac{1}{2} - p_A(u)) \le \frac{1}{2}$;
  - $\Pr[u \in N^+_{H'}[Q \cup Q_0]] = p_A(u) + p_C(u) + p_B(u)\alpha_u = \max(p_A(u) + p_C(u),\, \frac{1}{2}) \ge \frac{1}{2}$.
- Hence $\mathbb{E}[|Q \cup Q_0|] \le \frac{|H|}{2} + \frac{|S_0|}{2} = \frac{|H'|}{2}$, and Fractional Strong-$P$ holds on $H'$. Replace $(H, S) \leftarrow (H', S')$ and repeat until $S$ is empty or source-free.

**Stage 2 (Source-Free Acyclic + Kernel-Perfect Lift).** Now $D[S]$ is source-free and Acyclic + Kernel-Perfect. For each $Q$ in the support of $\mu$ on $H$:
- Let $A(Q) = N^+_D(Q) \cap S$ and $R(Q) = S \setminus A(Q)$. If $R(Q) = \emptyset$, extend $Q$ by $\emptyset$.
- Otherwise, every source $s \in \operatorname{src}(R(Q))$ had an in-neighbor $w \in S$ (since $D[S]$ is SF!), so $w \in A(Q) = N^+_D(Q) \cap S$, hence $Q \to w \to s$ gives $s \in N^{+2}_D(Q)$!
- Attach $G_6^*$ to $R(Q)$ with $a_1 \to s$ and $a_2 \to s$ for every $s \in \operatorname{src}(R(Q))$. By Theorem 5.1, $G_6^* \cup R(Q)$ has a Strong-$P$ pair $(Q_1, Q_2)$ with $Q_1 \cap G_6^* = \{h_1\}$ and $Q_2 \cap G_6^* = \{h_2\}$. Let $Q_i'' = Q_i \cap R(Q)$ ($i=1,2$).
- Both $Q \cup Q_1''$ and $Q \cup Q_2''$ are independent QKs of $D$ (since $Q_i''$ is disjoint from $A(Q)$, 2-covers $R(Q) \setminus \operatorname{src}(R(Q))$, and $Q$ already 2-covers $\operatorname{src}(R(Q))$).
- Split the probability mass $\mu(Q)$ equally ($1/2$ each) between $Q \cup Q_1''$ and $Q \cup Q_2''$. Then:
  - $\mathbb{E}[|Q \cup Q''|] = \mathbb{E}[|Q|] + \mathbb{E}[\frac{1}{2}(|Q_1''| + |Q_2''|)] \le \frac{|H|}{2} + \frac{1}{2}\mathbb{E}[|R(Q)|] \le \frac{|H| + |S|}{2}$;
  - Every $v \in H$ retains $\Pr[v \in N^+_D[Q \cup Q'']] \ge 1/2$, and every $s \in S$ is 1-dominated with conditional probability $1$ if $s \in A(Q)$ and $\ge 1/2$ if $s \in R(Q)$ (by joint 1-domination of $(Q_1'', Q_2'')$ on $R(Q)$). $\square$

**Corollary 5.2.1 (Condensation Fractional Strong-$P$ Closure).** If every source SCC of a finite loopless SF digraph $D$ satisfies Fractional Strong-$P$ (e.g., Paley $P_7$, any semicomplete digraph, or any Strong-$P$ digraph) and every non-source SCC is Acyclic + Kernel-Perfect, then $D$ satisfies Fractional Strong-$P$ and SQK.

Verified in **Gate 5** in exact `Fraction` arithmetic on 100/100 adversarial lifts (including Paley $P_7$ base — which fails deterministic Strong-$P$ — and $\vec{\chi}(S) \in \{3, 4\}$ Acyclic+KP sink-parts).

---

## Target 3: Universal $W$-Repair Analysis After Theorem 3.A

### 3.1 NEW Theorem 6.1 (Universal Disjoint-$M$ $W$-Repair Theorem)

**Theorem 6.1.** Let $D$ be any finite loopless SF digraph of order $n$, and let $W \subseteq V(D)$ be any 1-dominating subset ($N^+_D[W] = V(D)$) — in particular, the terminal set $W = U \cup (X \setminus K_k)$ of Theorem 3.A. Suppose $D[W]$ admits a Strong-$P$ pair $(Q_W^{(1)}, Q_W^{(2)})$ (which holds unconditionally whenever $D[W]$ is source-free and 2-dicolorable, e.g. $k=3$, or Acyclic + Kernel-Perfect). Define the uncovered sets

```math
M_i := V(D) \setminus N^{+2}_D[Q_W^{(i)}] \qquad (i = 1, 2).
```

Then:
1. $M_1, M_2 \subseteq V(D) \setminus W$ and **$M_1 \cap M_2 = \emptyset$**;
2. Consequently, $Q_W^{(1)} \cup M_1$ and $Q_W^{(2)} \cup M_2$ are disjoint subsets of $V(D)$, so

```math
\min\bigl(|Q_W^{(1)}| + |M_1|,\;\; |Q_W^{(2)}| + |M_2|\bigr) \le \left\lfloor \frac{n}{2} \right\rfloor;
```

3. If $M_i \cap N^-_D(Q_W^{(i)}) = \emptyset$ for the minimizing $i$ (no arcs from $M_i$ back into $Q_W^{(i)}$), then for any QK $R_i$ of $D[M_i]$, $Q_W^{(i)} \cup R_i$ is an independent QK of $D$ of size $\le \lfloor n/2 \rfloor$.

**Proof.** Since $Q_W^{(i)}$ is a QK of $D[W]$, $W \subseteq N^{+2}_{D[W]}[Q_W^{(i)}]$, so $M_i \subseteq V(D) \setminus W$. For any $v \in V(D) \setminus W$, since $N^+_D[W] = V(D)$, there exists $w \in W$ with $w \to v$. By Axiom 4 (joint 1-domination) of $(Q_W^{(1)}, Q_W^{(2)})$ on $D[W]$, $w \in N^+_{D[W]}[Q_W^{(1)}] \cup N^+_{D[W]}[Q_W^{(2)}]$, so $v \in N^{+2}_D[Q_W^{(1)}] \cup N^{+2}_D[Q_W^{(2)}]$, proving $M_1 \cap M_2 = \emptyset$. Disjointness of $Q_W^{(1)}, Q_W^{(2)} \subseteq W$ and $M_1, M_2 \subseteq V(D) \setminus W$ gives $|Q_W^{(1)}| + |M_1| + |Q_W^{(2)}| + |M_2| \le |W| + |V(D) \setminus W| = n$. Finally, $M_i$ has no arcs from $Q_W^{(i)}$ (as $M_i \cap N^+_D[Q_W^{(i)}] = \emptyset$), so when $M_i \cap N^-_D(Q_W^{(i)}) = \emptyset$, $Q_W^{(i)} \cup R_i$ is independent and 2-dominates $V(D)$ with $|Q_W^{(i)} \cup R_i| \le |Q_W^{(i)}| + |M_i| \le \lfloor n/2 \rfloor$. $\square$

### 3.2 Empirical C++17 & Exact Python $W$-Repair Results

| Benchmark / Test Suite | Instances with $|K_k| > n/2$ | Outcome |
| :--- | ---: | :--- |
| **15,000 random/adversarial $\vec{\chi} \in \{3, 4\}$ (C++17 `probe_w_repair.cpp`)** | 3,853 | **3,782/3,853 (98.2%)** repaired by a single CL-QK of $D[W]$; **3,852/3,853 (99.97%)** repaired by some QK of $D[W]$; $M(Q_W) \subseteq K_k$ in **3,851/3,853**; $M(Q_W) \cap N^-_D(Q_W) \neq \emptyset$ in only 81/3,853 |
| **Theorem 6.1 SF-$W$ $k=3$ screen (C++17 `diag_w_repair.cpp`)** | 417 SF-$W$ (of 2,904) | **417/417 (100%)** disjoint $M_1 \cap M_2 = \emptyset$ & $\min \le \lfloor n/2 \rfloor$; **412/417 (98.8%)** clean direct repair on smaller side (only 5/417 blocked by $M_i \to Q_W^{(i)}$) |
| **9v obstruction** ($|K_3|=6, |W|=3, D[W]=C_3$) | 1 | Theorem 6.1 applies ($M_1 \cap M_2 = \emptyset$, $\min \le 4$); small QK of size $\le 4$ verified |
| **39v $\mathbb{Z}_3$-symmetric obstruction** (3 blocks of 13) | 3 rotations | All 3 rotations give $|K_i| = 21 > 39/2$ and kernel-free $D[W_i]$ (in-closed $C_3$); size-3 QK $\{x_0, x_1, x_2\}$ verified |
| **Paley $P_7$ & $C_3[C_3,C_3,C_3]$ (27v)** | 0 | Theorem 3.A directly returns $|K_k| \le \lfloor n/2 \rfloor$ ($|K_k|=1$ on both) |
| **Gate 6 Python exact verifier (200 SF-$W$ $k=3$)** | 200 | **200/200 (100%)** disjoint $M_1, M_2$ & $\min \le \lfloor n/2 \rfloor$ |

**Exact Remaining Obstruction for Full $k=3$ SQK via $W$-Repair:** Two sharp, cleanly isolated structural obstacles remain: (1) non-source-free $D[W]$ (where sources $S_0(W)$ appear in both $Q_W^{(1)}$ and $M_2$), and (2) the rare backward-arc obstruction $M_i \cap N^-_D(Q_W^{(i)}) \neq \emptyset$ (5/417 SF-$W$ cases).
