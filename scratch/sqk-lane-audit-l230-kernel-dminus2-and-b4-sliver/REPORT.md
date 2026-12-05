# SQK Lane 234 — Independent Audit of Lane 230, Kernel-Admitting $\Delta^- \le 2$ Strong-$P$, and $|B|=4$ ($\alpha(D) \le 2$) Sliver Closures

**Repository:** `usehoplite/solved-conjectures`  
**Scratch directory:** `scratch/sqk-lane-audit-l230-kernel-dminus2-and-b4-sliver/`  
**Audited lane:** Lane 230 (`sc_dff2e6c650a274f470a6274ff4422509c61bbeb3f107954bd5858000c09fc62b`)  
**Verifier:** `verify_all.py` (exact integer / `fractions.Fraction` arithmetic; exits 0)

---

## Executive Summary

| Target | Result / Verdict | Status | Exact Verification |
|---|---|---|---|
| **Target 1: Audit of Lane 230 (`sc_dff2e6c650a274f470a6274ff4422509c61bbeb3f107954bd5858000c09fc62b`)** | Sharp catches (`W6_KSwap`, `D18`, `T1`, `W8`, `W14_shift`), Theorems 2.A–2.D, Lemmas 3.1 & 3.3, Theorem 3.3 all independently re-derived and confirmed | **VERIFIED** (with exact scope qualifications below) | Suite 1: 5 catches + 120 Thm 2.A–2.D instances + 20 Lemma 3.3 edge checks + 80 exact `Fraction` Thm 3.3 lifts |
| **Target 2: Kernel-admitting $\Delta^- \le 2$ SF Strong-$P$** | **12-vertex witness `W12`** refutes $K \subseteq Q_1 \cup Q_2$ (simultaneous escaper of Fixed-$K$, 2.B, 2.C-$K$-part, 2.D, and 2.E); proved **Theorem 2.E** (Universal $B(u)$-Absorption Lemma), **Corollary 2.E.1** (unconditional pigeonhole closure for 2-in-regular cycle-only $H$ with $|H| \le 17$), and **Theorem 2.F** (Double-Anchor $C_1$-Cover closing `W12` and its infinite family) | **PROVED** (exact scope; full universal $\Delta^- \le 2$ Strong-$P$ remains open for general non-$K$-partition multi-cycle digraphs) | Suite 2: `W12` exhaustive QK enumeration (0 $K$-partition SP pairs; closed by Thm 2.F) + 125 constructive instances + 48,286/48,286 C++17 `probe_t2_babsorb.cpp` checks |
| **Target 3: $|B|=4, \alpha(D) \le 2$ $C_4$-proxy-cycle JSS sliver** | Proved **Theorem 3.4** (Universal $\alpha(G) \le 2$ Half-Coverage Lemma), **Theorem 3.5** (Universal Augmented Blocking-King Coverage & $z_0/z_1$ Dichotomy), and **Theorem 3.6** (exact graph-coupled closures in Regimes (a)–(d)); identified hostile 9-vertex witness where every single $z_0$-avoiding QK drops to $4/10 < 1/2$ while the 50/50 $M$-safe mix yields $\Phi = +2$ | **PROVED** in Regimes (a)–(d); general remaining regime ($p(B) < \tfrac{1}{2}p(P)$, $p(A_K) < p(R_0)$, $R_0 \cup S_0 \not\subseteq N^+[y]$) empirically 0/400 failures under adversarial MWU, analytically open | Suite 3: 50 Thm 3.4 digraphs + 200 strict sliver exact `Fraction` lifts (100 zero-$m$, 100 heavy-$M$) + hostile 9v and $z_0=z_1$ 8v witnesses |

---

## Definitions & Conventions

Let $D = (V, A)$ be a finite loopless digraph. For $S \subseteq V$:
- $N^+_D(S) = \{v \in V : \exists u \in S,\; u \to v\}$, $N^+_D[S] = S \cup N^+_D(S)$, and $N^{+,2}_D[S] = N^+_D[N^+_D[S]]$.
- $D$ is **source-free (SF)** if $d^-_D(v) \ge 1$ for all $v \in V$, and **sink-free** if $d^+_D(v) \ge 1$ for all $v \in V$.
- $K \subseteq V$ is a **kernel** if $K$ is independent and $N^+_D[K] = V$.
- $Q \subseteq V$ is an **independent quasi-kernel (QK)** if $Q$ is independent and $N^{+,2}_D[Q] = V$.
- $(Q_1, Q_2)$ is a **Strong-$P$ pair** of $D$ if $Q_1, Q_2$ are disjoint independent QKs of $D$ with $N^+_D[Q_1] \cup N^+_D[Q_2] = V$.
- For JSS on a partition $V = P \sqcup M$ with nonnegative weights $p : P \to \mathbb{R}_{\ge 0}$, $m : M \to \mathbb{R}_{\ge 0}$, a probability distribution $\mu$ over independent QKs of $D$ has potential
  $$\Phi(\mu) = \Bigl(\mathbb{E}_{Q \sim \mu}[p(N^+_D[Q] \cap P)] - \tfrac{1}{2} p(P)\Bigr) + \Bigl(\tfrac{1}{2} m(M) - \mathbb{E}_{Q \sim \mu}[m(Q \cap M)]\Bigr).$$
  We call $\mu$ **$M$-safe** if $\mu(\{Q : z \in Q\}) \le \tfrac{1}{2}$ for every $z \in M$; any $M$-safe $\mu$ with $\mathbb{E}_{Q \sim \mu}[p(N^+_D[Q] \cap P)] \ge \tfrac{1}{2} p(P)$ satisfies $\Phi(\mu) \ge 0$ simultaneously for all $m : M \to \mathbb{R}_{\ge 0}$.

---

## Target 1: Independent Audit of Lane 230 (`sc_dff2e6c650a274f470a6274ff4422509c61bbeb3f107954bd5858000c09fc62b`)

### 1.1 Theorem 2.A — Universal Sink-Deletion for Strong-$P$ (**VERIFIED, FULLY UNIVERSAL**)

**Theorem 2.A.** *Let $D$ be **any** finite loopless source-free digraph (arbitrary in/out-degrees, possibly disconnected, possibly with digons). Suppose $z \in V(D)$ is a sink ($N^+_D(z) = \emptyset$). Then $D' = D - z$ is finite, loopless, and source-free, and every Strong-$P$ pair $(Q_1, Q_2)$ of $D'$ lifts to a Strong-$P$ pair $(Q_1', Q_2')$ of $D$.*

**Proof (all edge cases checked).**
1. *Source-freeness & digons:* Because $N^+_D(z) = \emptyset$, $z$ cannot lie in any digon, and deleting $z$ does not decrease $d^-(v)$ for any $v \in V(D')$. Thus $D'$ is finite, loopless, and source-free. Since $D$ is source-free, $N^-_D(z) \subseteq V(D')$ is nonempty.
2. *Preservation on $V(D')$:* For any $Q \subseteq V(D')$, $N^+_D(z) = \emptyset$ implies $N^+_D[Q] \cap V(D') = N^+_{D'}[Q]$ and $N^{+,2}_D[Q] \cap V(D') = N^{+,2}_{D'}[Q] = V(D')$.
3. *Lifting $(Q_1, Q_2)$:*
   - **Case 1 ($N^-_D(z) \cap Q_1 \neq \emptyset$):** Then $z \in N^+_D(Q_1) \subseteq N^+_D[Q_1] \subseteq N^{+,2}_D[Q_1]$.
     - If $N^-_D(z) \cap N^+_{D'}[Q_2] \neq \emptyset$, then $z \in N^{+,2}_D[Q_2]$ as well, so $(Q_1, Q_2)$ is already a Strong-$P$ pair of $D$.
     - Otherwise $N^-_D(z) \cap N^+_{D'}[Q_2] = \emptyset$, which in particular gives $N^-_D(z) \cap Q_2 = \emptyset$. Since $N^+_D(z) = \emptyset$, $z$ has no arcs in either direction to $Q_2$. Set $Q_1' = Q_1$ and $Q_2' = Q_2 \cup \{z\}$. Then $Q_1' \cap Q_2' = \emptyset$ (as $z \notin V(D') \supseteq Q_1$), both are independent, $z \in Q_2'$ gives $N^+_D[Q_1'] \cup N^+_D[Q_2'] = V(D)$ and $z \in N^{+,2}_D[Q_2']$, and $z \in N^+_D(Q_1)$ gives $z \in N^{+,2}_D[Q_1']$.
   - **Case 2 ($N^-_D(z) \cap Q_2 \neq \emptyset$):** Symmetric to Case 1.
   - **Case 3 ($N^-_D(z) \cap (Q_1 \cup Q_2) = \emptyset$):** Since $N^-_D(z) \neq \emptyset$ and $N^+_{D'}[Q_1] \cup N^+_{D'}[Q_2] = V(D')$, at least one of $N^+_{D'}[Q_1], N^+_{D'}[Q_2]$ intersects $N^-_D(z)$; WLOG $N^-_D(z) \cap N^+_{D'}[Q_1] \neq \emptyset$, so $z \in N^{+,2}_D[Q_1]$. Since $N^-_D(z) \cap Q_2 = \emptyset$ and $N^+_D(z) = \emptyset$, setting $Q_1' = Q_1$ and $Q_2' = Q_2 \cup \{z\}$ yields disjoint independent QKs of $D$ with $N^+_D[Q_1'] \cup N^+_D[Q_2'] = V(D)$.
4. *Cascaded sinks & hereditary closure:* Deleting $z$ may create new sinks in $D'$. Iterating until no sinks remain terminates at a nonempty sink-free, source-free induced subdigraph $D_{\mathrm{core}}$ (nonempty since every finite nonempty SF digraph contains a directed cycle, whose vertices never become sinks). Moreover, sink deletion preserves $\Delta^- \le d$, $\alpha \le k$, and kernel-admitting (if $K$ is a kernel of $D$, then $K \setminus \{z\}$ is a kernel of $D - z$ since $N^+_D(z) = \emptyset$). $\square$

### 1.2 Audit of Sharp Catches & Theorems 2.B, 2.C, 2.D (**VERIFIED**)

In any sink-free kernel-admitting $\Delta^- \le 2$ SF digraph $D$ with kernel $K$ and $H = D - K$:
- Every $v \in H$ has $d^-_K(v) \ge 1$ and $d^-_D(v) \le 2$, so $d^-_H(v) \le 1$. Thus $H$ is a disjoint union of **in-functional components** (directed cycles with rooted out-trees hanging off them, or rooted out-trees). Every cycle vertex $v$ has a unique kernel parent $k(v) \in K$.
- **Sharp catches confirmed (Suite 1.1):**
  - `W6_KSwap` ($n=6$): 0 fixed-$K$ mates; closed by Thm 2.D ($\{3,4\}, \{1,5\}$).
  - `D18`, `T1` ($n=18$, 2-in-regular, sink-free, 3 disjoint $C_3$'s in $H$, $K_{3,3}$ blockers in $K$): 0 fixed-$K$ mates and 0 sinks in $K$, confirming Lane 228's Sink-$B_K$ theorem is vacuously inapplicable; both closed by Thm 2.B (and Corollary 2.E.1).
  - `W8` ($n=8$, digon-blocked $C_3$ plus $C_2$) and `W14_shift` ($n=14$, digon-blocked $C_7$): 0 fixed-$K$ mates, and naive $K \setminus \{k(u)\}$ fails to 2-cover $k(u)$ for every $u$ on the odd cycle; both closed by Thm 2.C.
- **Theorems 2.B, 2.C, 2.D** hold under their exact stated hypotheses and are verified on 30 exact instances each (120 total with Thm 2.A in Suite 1.2).

### 1.3 Audit of Target 3 of Lane 230: Lemma 3.1, Lemma 3.3, Theorem 3.3 (**VERIFIED**)

- **Lemma 3.3 (Avoid-Any-Vertex QK — UNIVERSAL for all finite loopless SF digraphs):** Let $D$ be any finite loopless SF digraph and $v \in V(D)$. Choose $u \in N^-_D(v)$ ($u \neq v$). Let $R = V(D) \setminus N^+_D[u]$, so $u, v \notin R$. By Chvátal–Lovász (1974), $D[R]$ admits an independent QK $Q' \subseteq R$ (taking $Q' = \emptyset$ if $R = \emptyset$). If $u \in N^+_D(Q')$, set $Q = Q'$ (then $u \in N^+_D(Q)$ and $N^+_D(u) \subseteq N^{+,2}_D[Q]$); otherwise set $Q = Q' \cup \{u\}$ (independent since $Q' \subseteq R$ has no arcs from $u$ and $u \notin N^+_D(Q')$, and $N^{+,2}_D[Q] \supseteq R \cup N^+_D[u] = V(D)$). In both cases $v \notin Q$. Works for $n=2$ digons, sinks, digon $u \leftrightarrow v$, and disconnected digraphs. Verified across 20 edge-case checks in Suite 1.3.
- **Lemma 3.1 ($R_0$-$B_P$-$S_0$ partition & $A_K$ non-edge coupling) and Theorem 3.3 ($M$-king-only 50/50 $M$-safe mixing):** Independently verified across 80 strict exact `Fraction` lifts (40 zero-$m$, 40 heavy-$M$) in Suite 1.3.

---

## Target 2: Kernel-Admitting $\Delta^- \le 2$ SF Digraphs

### 2.1 Exact 12-Vertex Witness `W12` (Refuting $K \subseteq Q_1 \cup Q_2$)

Consider the 12-vertex digraph `W12` with $H = C_1 \cup C_2$, $C_1 = (0 \to 1 \to 2 \to 0)$, $C_2 = (9 \to 10 \to 11 \to 9)$, and $K = \{3, 4, 5, 6, 7, 8\}$:
- Digons on $C_1$: $0 \leftrightarrow 3$, $1 \leftrightarrow 4$, $2 \leftrightarrow 5$ ($d^-(3)=d^-(4)=d^-(5)=1$).
- Pair-blockers in $K$ to $C_2$: $\{0, 1\} \to 6 \to 9$, $\{2, 0\} \to 7 \to 10$, $\{1, 2\} \to 8 \to 11$ ($d^-(6)=d^-(7)=d^-(8)=2$).

**Properties (verified by exhaustive QK enumeration in Suite 2.1):**
- `W12` is source-free, sink-free, $\Delta^-(\text{W12}) = 2$, and $K$ is a kernel.
- **Proposition (No $K$-partition Strong-$P$ pair).** *`W12` has **zero** Strong-$P$ pairs $(Q_1, Q_2)$ with $K \subseteq Q_1 \cup Q_2$.*
  - *Proof:* Suppose $K \subseteq Q_1 \cup Q_2$. Partition $\{3, 4, 5\}$ between $Q_1, Q_2$; WLOG $|Q_2 \cap \{3, 4, 5\}| \le 1$.
    - If $Q_2 \cap \{3, 4, 5\} = \emptyset$, then $Q_2$ must 1-cover all of $\{0, 1, 2\}$ to 2-cover $\{3, 4, 5\}$, impossible for an independent subset of $C_1$.
    - If $Q_2 \cap \{3, 4, 5\} = \{5\}$ and $Q_1 \cap \{3, 4, 5\} = \{3, 4\}$, then $0, 1 \notin Q_1$. If $2 \notin Q_1$, then $Q_1 \cap C_1 = \emptyset$, so $2 \notin N^+[Q_1]$ and $5 \notin N^{+,2}[Q_1]$. If $2 \in Q_1$, then $2 \to 7, 8$ forces $7, 8 \in Q_2$, which forbids $0, 1, 2$ from $Q_2$, so $Q_2 \cap C_1 = \emptyset$ and $Q_2$ cannot 1-cover $0, 1$ (hence fails to 2-cover $3, 4$). Contradiction. $\square$
- Consequently, `W12` simultaneously defeats Fixed-$K$, Thm 2.B, Thm 2.C ($K$-partition), Thm 2.D, and Thm 2.E.
- Yet `W12` **does** satisfy Strong-$P$ via $Q_1 = \{3, 1, 10\}$, $Q_2 = \{4, 2, 11\}$ (dropping $\{5, 6, 7, 8\}$ from $Q_1 \cup Q_2$), which motivates Theorem 2.F.

### 2.2 Theorem 2.E — Universal $B(u)$-Absorption Lemma (**PROVED, UNCONDITIONAL**)

**Theorem 2.E (Universal $B(u)$-Absorption Lemma).** *Let $D$ be any finite loopless SF $\Delta^- \le 2$ digraph with kernel $K$ and $H = D - K$. Let $C_1, \dots, C_r$ be the odd directed cycles of $H$, and let $u = (u_1, \dots, u_r) \in \prod_{i=1}^r C_i$ be any skip tuple. Define $U = \{u_1, \dots, u_r\}$, $B(u) = \{x \in K : N^-_D(x) \subseteq U\}$, and $F = U \cup N^+_D(B(u))$. Let $H_2 \subseteq H \setminus F$ be the greedy independent set in $H \setminus F$ (on each cycle $C$: alternating if $C \cap F = \emptyset$, otherwise walking forward from a vertex of $C \cap F$; then greedily down all out-trees). Then $Q_2 = B(u) \cup H_2$ is **always** an independent QK of $D$ satisfying $H \setminus U \subseteq N^+_D[Q_2]$.*

**Proof.**
1. *Independence:* $B(u) \subseteq K$ is independent; $H_2$ is independent in $H$ (any cycle with $C \cap F \neq \emptyset$ breaks wrap-around at $C \cap F$; any cycle with $C \cap F = \emptyset$ is even since $U$ hits every odd cycle). Since $N^+_D(B(u)) \cup N^-_D(B(u)) \subseteq F$ and $H_2 \cap F = \emptyset$, there are no arcs between $B(u)$ and $H_2$.
2. *1-coverage of $H \setminus U$:* Every $v \in N^+_D(B(u))$ is 1-covered by $B(u) \subseteq Q_2$. Every $v \in H \setminus F$ not placed in $H_2$ was blocked by its unique $H$-parent $v^- \in H_2$, so $v \in N^+_D(H_2)$. Thus $H \setminus U \subseteq N^+_D(B(u)) \cup (H \setminus F) \subseteq N^+_D[Q_2]$.
3. *2-coverage of $V(D)$:* Every $u_i \in U$ has its cycle predecessor $u_i^- \in C_i \setminus \{u_i\} \subseteq H \setminus U \subseteq N^+_D[Q_2]$, so $u_i \in N^{+,2}_D[Q_2]$. Every $x \in B(u)$ is in $Q_2$. Every $x \in K \setminus B(u)$ has an in-neighbor $w \in H \setminus U \subseteq N^+_D[Q_2]$, so $x \in N^{+,2}_D[Q_2]$. $\square$

*C++17 check (`probe_t2_babsorb.cpp`, `timeout 20s`):* Tested on 48,286 random sink-free kernel-admitting $\Delta^- \le 2$ SF digraphs: `Q2` passed `is_qk` on 48,286/48,286 (100%), and `Q1 = (K \ B(u)) U H1` closed Strong-$P$ on 48,286/48,286 random instances (showing `W12`-type digon+pair-blocker obstructions are structurally rare).

### 2.3 Corollary 2.E.1 — Unconditional Pigeonhole Closure for 2-In-Regular Cycle-Only $H$ (**PROVED**)

**Corollary 2.E.1.** *Let $D$ be a finite loopless sink-free **2-in-regular** digraph with kernel $K$ such that $H = D - K$ is a disjoint union of directed cycles (odd cycles $C_1, \dots, C_r$ of lengths $L_1, \dots, L_r \ge 3$ and possibly even cycles). If $|H| \le 17$ (more generally, if $\sum_{v \in H} (L_{i(k(v))} L_{j(k(v))})^{-1} < 2$, counting only $v$ whose unique kernel parent $k(v)$ has in-neighbors in two distinct odd cycles), then $D$ has a Strong-$P$ pair $(K \setminus B(u), B(u) \cup H_2)$.*

**Proof.** For a uniformly random skip tuple $u \in \prod_{i=1}^r C_i$, each $x \in K$ has $d^-(x) = 2$, so $\Pr[x \in B(u)] = (L_i L_j)^{-1} \le 1/9$ if $N^-(x)$ hits two distinct odd cycles $C_i, C_j$, and $0$ otherwise. Let $W(u) = N^+_D(B(u)) \subseteq H$. Since every $v \in H$ has a unique kernel parent $k(v) \in K$,
$$\mathbb{E}_u[|W(u)|] = \sum_{v \in H} \Pr[k(v) \in B(u)] \le \frac{|H|}{9} < 2 \quad (\text{for } |H| \le 17).$$
Hence there exists a tuple $u$ with $|W(u)| \le 1$. Set $Q_1 = K \setminus B(u)$ and $Q_2 = B(u) \cup H_2$ (Theorem 2.E). Then $Q_1 \cap Q_2 = \emptyset$, $Q_1$ is independent, and $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$ (since $H \setminus U \subseteq N^+_D[Q_2]$ and each $u_i \in U$ has $k(u_i) \in K = Q_1 \cup B(u) \subseteq Q_1 \cup Q_2$). Finally, $H \setminus W(u) \subseteq N^+_D(Q_1)$. Because $|W(u)| \le 1$:
- the (at most one) vertex $v \in W(u)$ has its cycle predecessor $v^- \in H \setminus W(u) \subseteq N^+_D(Q_1)$, so $v \in N^{+,2}_D[Q_1]$;
- every $x \in B(u)$ has $|N^-_D(x)| = 2 > 1 \ge |W(u)|$, so $N^-_D(x) \cap (H \setminus W(u)) \neq \emptyset$, giving $x \in N^{+,2}_D[Q_1]$.
Thus $Q_1$ is a QK and $(Q_1, Q_2)$ is a Strong-$P$ pair. $\square$

### 2.4 Theorem 2.F — Double-Anchor $C_1$-Cover (**PROVED**, Closing `W12` and Its Infinite Family)

**Theorem 2.F.** *Let $D$ be a finite loopless SF $\Delta^- \le 2$ digraph with kernel $K$ and $H = D - K$. Suppose $H$ contains an odd cycle $C_1 = (0 \to 1 \to \dots \to L_1 - 1 \to 0)$ ($L_1 \ge 3$) such that:*
1. *$k(0), k(1) \in K$ are distinct, $0 \to k(0)$, $1 \to k(1)$, $k(0)$ has no arcs to/from $\{1, 3, \dots, L_1-2\} \cup (H \setminus C_1)$, and $k(1)$ has no arcs to/from $\{2, 4, \dots, L_1-1\} \cup (H \setminus C_1)$;*
2. *every $x \in K \setminus \{k(0), k(1)\}$ has an in-neighbor in $C_1 \setminus \{0\}$;*
3. *$H' = H \setminus C_1$ is source-free (i.e. every component of $H'$ contains a directed cycle).*

*Then $D$ admits a Strong-$P$ pair.*

**Proof.** Since every component of $H'$ is a directed cycle (even or odd, length $\ge 2$) with rooted out-trees hanging off it, every cycle $C$ has a Strong-$P$ pair (alternating for even $L$; $\{c_1, c_3, \dots, c_{L-2}\}$ and $\{c_2, c_4, \dots, c_{L-1}\}$ for odd $L \ge 3$), which lifts to a Strong-$P$ pair $(A_1, A_2)$ of $H'$ by Theorem 2.A. Set
$$Q_1 = \{k(0)\} \cup \{1, 3, \dots, L_1 - 2\} \cup A_1, \qquad Q_2 = \{k(1)\} \cup \{2, 4, \dots, L_1 - 1\} \cup A_2.$$
- *Disjointness & independence:* Immediate from (1) and the fact that $C_1$ is a connected component of $H$.
- *1-coverage:* Both $Q_1$ and $Q_2$ 1-cover all of $C_1$; $A_1 \cup A_2$ 1-covers $H'$; $k(0) \in Q_1$, $k(1) \in Q_2$; and every $x \in K \setminus \{k(0), k(1)\}$ has an in-neighbor in $C_1 \setminus \{0\} \subseteq Q_1 \cup Q_2$, so $x \in N^+_D[Q_1] \cup N^+_D[Q_2]$.
- *2-coverage:* $C_1 \subseteq N^+_D[Q_i]$ and $H' \subseteq N^{+,2}_{H'}[A_i] \subseteq N^{+,2}_D[Q_i]$ for $i \in \{1, 2\}$. Since every $x \in K$ has an in-neighbor in $C_1 \subseteq N^+_D[Q_i]$, $K \subseteq N^{+,2}_D[Q_i]$ for $i \in \{1, 2\}$. $\square$

---

## Target 3: Arbitrary-$K$ $|B|=4$ ($\alpha(D) \le 2$) $C_4$-Proxy-Cycle JSS Sliver

### 3.1 Theorem 3.4 — Universal $\alpha(G) \le 2$ Half-Coverage Lemma (**PROVED, FULLY UNIVERSAL**)

**Theorem 3.4.** *Let $G = (V, A)$ be **any** finite loopless digraph with $\alpha(G) \le 2$ (allowing sources, sinks, digons, and disconnected components) and let $q : V \to \mathbb{R}_{\ge 0}$ be any nonnegative vertex weight function. Then there exists an independent set $I \subseteq V$ with $|I| \in \{1, 2\}$ such that*
$$q(N^+_G[I]) \ge \frac{1}{2} q(V).$$

**Proof.** If $q(V) = 0$ the claim is trivial; assume $Q = q(V) > 0$. For each $u \in V$, let $U(u) = \{w \in V \setminus \{u\} : u \not\to w \text{ and } w \not\to u\}$. Because $\alpha(G) \le 2$, $G[U(u)]$ is **semicomplete** (no non-edges).
- If $U(u) = \emptyset$, set $I(u) = \{u\}$.
- If $U(u) \neq \emptyset$, since $G[U(u)]$ is semicomplete,
  $$\sum_{w \in U(u)} q(w) \cdot q(N^+_G[w] \cap U(u)) \ge \sum_{w \in U(u)} q(w)^2 + \sum_{\{w, w'\} \subseteq U(u)} q(w) q(w') \ge \frac{1}{2} q(U(u))^2,$$
  so there exists $w(u) \in U(u)$ with $q(N^+_G[w(u)] \cap U(u)) \ge \frac{1}{2} q(U(u))$. Set $I(u) = \{u, w(u)\}$, which is independent. Since $N^+_G[u] \cap U(u) = \emptyset$,
  $$q(N^+_G[I(u)]) \ge q(N^+_G[u]) + \frac{1}{2} q(U(u)).$$

Summing $q(u) \cdot q(N^+_G[I(u)])$ over all $u \in V$, every diagonal term contributes $q(u)^2$, every single arc $\{u, v\}$ contributes $q(u)q(v)$, every digon contributes $2 q(u) q(v) \ge q(u) q(v)$, and every non-edge $\{u, v\}$ contributes $\frac{1}{2} q(u)q(v) + \frac{1}{2} q(v)q(u) = q(u)q(v)$. Therefore,
$$\sum_{u \in V} q(u) \cdot q(N^+_G[I(u)]) \ge \sum_{u \in V} q(u)^2 + \sum_{\{u, v\} \in \binom{V}{2}} q(u) q(v) = \frac{1}{2} Q^2 + \frac{1}{2} \sum_{u \in V} q(u)^2 \ge \frac{1}{2} Q^2.$$
Dividing by $Q > 0$ gives $\max_{u \in V} q(N^+_G[I(u)]) \ge \frac{1}{2} Q$. $\square$

### 3.2 Theorem 3.5 — Augmented Blocking-King Coverage & $z_0/z_1$ Dichotomy (**PROVED, UNIVERSAL**)

Let $D$ be a finite loopless SF digraph with $\alpha(D) \le 2$, $|B| = 4$ inducing $C_4 = (0 \to 1 \to 2 \to 3 \to 0)$, where $K = V \setminus B$ is the set of kings and neither $I_0 = \{0, 2\}$ nor $I_1 = \{1, 3\}$ is a QK.

**Theorem 3.5.**
1. *(Augmented King)* For any king $z \in K$ with $N^-_D(z) \cap B = \emptyset$ (in particular, any blocking king of $I_0$ or $I_1$, since $N^+_D[I_0] \supseteq B$ and $N^+_D[I_1] \supseteq B$), let $U_B = B \setminus N^+_D(z)$. By $\alpha(D) \le 2$, $U_B$ contains neither non-edge $\{0, 2\}$ nor $\{1, 3\}$, so $|U_B| \le 2$ and if $|U_B| = 2$ then $U_B = \{b, b+1\}$ for some $b \in B$. Setting $Q^*_z = \{z\}$ (if $|U_B| = 0$) or $Q^*_z = \{z, b\}$ (choosing the tail $b$ of the arc if $|U_B| = 2$) yields an independent QK $Q^*_z \subseteq \{z\} \cup B$ satisfying
   $$B \cup N^+_D[z] \subseteq N^+_D[Q^*_z].$$
2. *($z_0 / z_1$ Dichotomy)* For any blocking king $z_0 \in K$ of $I_0$, there exists a king $y \in K \setminus \{z_0\}$ with $N^-_D(y) \cap B = \emptyset$, and hence a **$z_0$-avoiding** independent QK $Q^*_y \subseteq \{y\} \cup B$ with $B \cup N^+_D[y] \subseteq N^+_D[Q^*_y]$.
   - *Proof:* Let $z_1 \in K$ block $I_1$. If $z_1 \neq z_0$, take $y = z_1$. If $z_1 = z_0$, then $z_0$ blocks both $I_0$ and $I_1$. Since $D$ is source-free and $N^-_D(z_0) \cap B = \emptyset$, pick $y \in N^-_D(z_0) \cap (K \setminus \{z_0\})$. Because $y \to z_0 \notin N^{+,2}_D[I_0] \cup N^{+,2}_D[I_1]$, no vertex of $I_0 \cup I_1 = B$ has an arc to $y$, so $N^-_D(y) \cap B = \emptyset$. Apply part (1) to $y$. $\square$

### 3.3 Theorem 3.6 — Proved Graph-Coupled Sliver Closures & Honest Boundary Analysis

Let $M = \{z_0\}$ where $z_0$ blocks $I_0$, $P = V \setminus \{z_0\}$, $K_P = K \setminus \{z_0\} = A_K \sqcup R_0 \sqcup S_0$ (where $A_K = N^+_D(z_0) \cap K_P$, $R_0 = (N^-_D(z_0) \setminus N^+_D(z_0)) \cap K_P$, $S_0 = \{s \in K_P : s \not\sim z_0\}$), and let $p : P \to \mathbb{R}_{\ge 0}$, $m(z_0) \ge 0$ be arbitrary. Let $Q_K \subseteq K_P$ be the $z_0$-avoiding QK from Theorem 3.4 on $D[K_P]$ ($p(N^+_D[Q_K] \cap K_P) \ge \tfrac{1}{2} p(K_P)$), let $s^* \in S_0$ satisfy $p(N^+_D[s^*] \cap S_0) \ge \tfrac{1}{2} p(S_0)$ (since $D[S_0]$ is semicomplete), and let $Q^*_y$ be the $z_0$-avoiding QK from Theorem 3.5(2).

**Theorem 3.6 (Proved $M$-Safe Closures).** *$\Phi(\mu) \ge 0$ holds unconditionally for all $m(z_0) \ge 0$ in each of the following regimes:*
- **(a) $p(B) \ge \tfrac{1}{2} p(P)$:** via $\mu = \delta_{Q^*_y}$ (weight $0$ on $z_0$, covers $B$).
- **(b) $p(A_K) \ge \tfrac{1}{2} p(K_P)$:** via $\mu = \tfrac{1}{2}\delta_{Q^*_{z_0}} + \tfrac{1}{2}\delta_{Q_K}$ (weight $\tfrac{1}{2}$ on $z_0$, coverage $\ge \tfrac{1}{2}(p(B)+p(A_K)) + \tfrac{1}{4}p(K_P) \ge \tfrac{1}{2}p(P)$).
- **(c) $z_0 \to B$ and $p(A_K) \ge p(R_0)$:** via $\mu = \tfrac{1}{2}\delta_{\{z_0, s^*\}} + \tfrac{1}{2}\delta_{Q_K}$ (weight $\tfrac{1}{2}$ on $z_0$, coverage $\ge \tfrac{1}{2}p(P) + \tfrac{1}{4}(p(A_K) - p(R_0)) \ge \tfrac{1}{2}p(P)$).
- **(d) $R_0 \cup S_0 \subseteq N^+_D[y]$ (which holds for the entire Suite 3 strict sliver family):** via $\mu = \tfrac{1}{2}\delta_{Q^*_{z_0}} + \tfrac{1}{2}\delta_{Q^*_y}$ (weight $\tfrac{1}{2}$ on $z_0$, coverage $\ge \tfrac{1}{2}(p(B)+p(A_K)) + \tfrac{1}{2}(p(B)+p(R_0)+p(S_0)) = \tfrac{1}{2}p(P) + \tfrac{1}{2}p(B) \ge \tfrac{1}{2}p(P)$). $\square$

**Sharp Boundary Witness & Remaining Open Gap (Suite 3.3):**
- A single $z_0$-avoiding QK is **not** always sufficient: on the explicit 9-vertex $|B|=4, \alpha(D) \le 2$ SF digraph in Suite 3.3 ($z_0 = 4$ non-adjacent to $0$ and $S_0 = \{6,7,8\}$, $z_1 = 5$, $0,2 \to S_0 \to 1,3,5$) with $p(0)=4, p(6)=p(7)=p(8)=2$ ($p(P)=10$), every $z_0$-avoiding QK covers at most $4 < 5 = \tfrac{1}{2}p(P)$, whereas the 50/50 $M$-safe mix $\tfrac{1}{2}\delta_{\{0,4\}} + \tfrac{1}{2}\delta_{\{8\}}$ achieves exact coverage $7$ ($\Phi = +2$ for all $m(4) \ge 0$).
- Across 400 general hostile $|B|=4, \alpha(D) \le 2$ $C_4$-proxy-cycle SF digraphs (including $z_0 = z_1$ and $z_0 \neq z_1$ without $y \to R_0 \cup S_0$) tested under multiplicative-weights adversarial $p$, the 50/50 $M$-safe mix had **0 failures** ($\min \text{mix}/p(P) = 0.5012$). However, a closed-form universal proof covering the general regime $p(B) < \tfrac{1}{2}p(P)$, $p(A_K) < p(R_0)$, $R_0 \cup S_0 \not\subseteq N^+_D[y]$ remains open.

---

## Reproducible Verification Receipt

Command:
```bash
python3 scratch/sqk-lane-audit-l230-kernel-dminus2-and-b4-sliver/verify_all.py && git status --short
```
All three suites use exact integer / `fractions.Fraction` arithmetic and exit 0, with zero tracked repository or Lean files modified.
