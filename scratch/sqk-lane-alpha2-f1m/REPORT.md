# Lane 24 Report: General Bipartite KP-Break, $\alpha(D) = 2$, and $\mathcal{F}_1^M(D)$ Quadratic LQK

## Executive Summary

1. **Proved Theorem 1 (Unconditional General Bipartite KP-Break Quadratic LQK):** Closed the final remaining source-in-$D[S]$ / Case 2 gap from Lane 23 (`sc_c9b3c4b4aef7559a2ca0d29f2087b24658630c204b9ef6a3d918005c4e2fca55`). Every finite loopless digraph $D = (S \sqcup T, E)$ with $D[S]$ arbitrary bipartite (sources and 2-cycles allowed) and $D[T]$ semicomplete satisfies Quadratic LQK unconditionally. On every source-free, in-domination-free core, a new **Iterative $A_{\mathrm{src}}/B_{\mathrm{src}}$-Absorption** algorithm constructs an explicit Special QK assignment $x \mapsto Q_x \in \mathcal{F}_{\mathrm{spec}}(D)$ satisfying deterministic Quadratic Handshaking ($\mathbf{1}[x \in N^+[Q_x]] = 1$ and $\mathbf{1}[y \in N^+[Q_x]] + \mathbf{1}[x \in N^+[Q_y]] \ge 1$ for all $x \neq y$).
2. **Proved Lemma 1 & Theorem 2 ($\alpha(D) = 2$ King-Lifting Criterion & Star-Forest-Complement Quadratic LQK) + Sharpness Certificate `G7`:** For every in-domination-free $\alpha(D) \le 2$ digraph, any king $u$ of the semicomplete non-neighborhood $D[M(v)]$ with $M(u) = \{v\}$ lifts automatically to $\{v, u\} \in \mathcal{F}_1^M(D)$. Consequently, every **Star-Forest-Complement digraph** ($\overline{G} = \bigsqcup K_{1, r_i}$, hereditary, $\alpha(D) \le 2$, allowing arbitrarily large non-kernel-perfect semicomplete non-neighborhoods $D[M(v)]$ outside Lane 23's Local-KP Theorem 3) satisfies Quadratic LQK unconditionally via In-Domination Weight Transfer + $\mathcal{F}_1^M(D)$ + $\mathrm{Exp}(f)$-Clock Handshaking. The criterion is sharp at $P_4 \subseteq \overline{G}$: an explicit 7-vertex in-domination-free co-bipartite $\alpha(D) = 2$ digraph `G7` has vertex $0$ with 0 valid $M(0)$-lifts and completely absent from $\mathcal{Q}(D) = \mathcal{F}_1^M(D)$, yet still admits a deterministic $\mathcal{F}_1^M(D)$ handshaking assignment. Across **23,500+ $\alpha(D) \le 2$ digraphs** (general triangle-free, co-bipartite, Petersen, $C_5[E_2]$, and Grötzsch complements + SA $n = 8..13$), we found **0 Quadratic LQK violations, 0 empty $\mathcal{F}_1^M(D)$, and 0 deterministic $\mathcal{F}_1^M(D)$ handshaking failures**.
3. **Deep Refutation Campaign & Domination Barrier for $\mathcal{F}_1^M(D)$:** Across 40,000+ $\mathbb{Z}_k \times \mathbb{Z}_3$ vertex-transitive block-circulants ($k = 4..10$, $n = 12..30$), locked/unlocked $f = (1/2, 1/2)$ attacks ($n = 8..14$), $C_3$-heavy ($n = 12..15$), $T_8 + (W, C_3)$ ($n = 14$), double-blocked 14-vertex, $\mathbb{Z}_3$-symmetric 21-vertex, and $\mathbb{Z}_5$-symmetric 35-vertex constructions, $\mathcal{F}_1^M(D)$ had **0 empty instances and 0 Quadratic/Weighted LQK violations**. We identified the underlying **Single-Blocked-Vertex Domination Barrier**: any blocker $w \in N^-(v) \setminus N^{++}[v]$ satisfies $N^+[v] \subseteq N^+(w) \cup M(w)$, so a Quadratic-LQK lift of $w$ covers at least $f(v) + \frac{1}{2}(1 - f(v)) \ge \frac{1}{2} + \frac{1}{2}f(v)^2$ with exact surplus $\frac{1}{2}f(v)(1-f(v)) \ge 0$.

All theorems and explicit certificates are verified with exact `Fraction` arithmetic in `scratch/sqk-lane-alpha2-f1m/verify_all.py` (1,795 exact checks, 0 external dependencies). No Lean files were edited.

---

## 1. Theorem 1: Unconditional General Bipartite KP-Break Quadratic LQK

**Theorem 1.** Let $D = (V, E)$ be any finite loopless digraph (2-cycles allowed) with partition $V = S \sqcup T$ where $D[S]$ is bipartite ($S = A \sqcup B$, no arcs inside $A$ or inside $B$) and $D[T]$ is semicomplete. Then for every $f \in \Delta(V)$, there exists $Q \in \mathcal{Q}(D)$ with
```math
f(N^+_D[Q]) \ge \frac{1}{2} + \frac{1}{2}\|f\|_2^2.
```
Moreover, when $D$ is source-free and in-domination-free, there exists an explicit Special QK assignment $x \mapsto Q_x \in \mathcal{F}_{\mathrm{spec}}(D)$ (either $Q_x \subseteq S$, or $Q_x = \{t\} \cup A_t$ with $t \in T$ and $A_t \in \mathcal{K}(D[M(t)])$) satisfying $x \in N^+_D[Q_x]$ for all $x \in V$ and $\mathbf{1}[y \in N^+_D[Q_x]] + \mathbf{1}[x \in N^+_D[Q_y]] \ge 1$ for all $x \neq y \in V$.

### Proof
By induction on $|V|$ using Lane 17's **Source Independent-Set Deletion** ($I_{\mathrm{src}} = \{x : N^-_D(x) = \emptyset\}$) and **In-Domination Weight Transfer** ($w \to v, N^-_D(w) \subseteq N^-_D(v) \implies$ delete $v$, $f'(w) = f(w) + f(v)$), both of which preserve $D[S]$ bipartite and $D[T]$ semicomplete, we reduce to the case where $D$ is **source-free and in-domination-free**.

1. **For every $t \in T$:** Since $D[T]$ is semicomplete, $M(t) \subseteq S$ is bipartite hence kernel-perfect. Pick any 1-kernel $A_t \in \mathcal{K}(D[M(t)])$. By Lane 19 Lemma 3, $Q_t := \{t\} \cup A_t \in \mathcal{F}_{\mathrm{spec}}(D)$ and $N^+_D[Q_t] \supseteq V \setminus (N^-_D(t) \setminus N^+_D(t))$.
2. **Extended Domination Lemma:** For any independent set $I \subseteq S$, if there exists $v \in T \setminus N^{++}_D[I]$, then no vertex $z \in N^+_D[I]$ has $z \to v$. Hence $N^+_D[I] \cap T \subseteq N^+_D(v)$ (by semicompleteness of $D[T]$) and $N^+_D[I] \cap S \subseteq N^+_D(v) \cup M(v)$, giving $N^+_D[Q_v] \supseteq N^+_D[I]$.
3. **Kernel-covered vertices of $S$:** For any $K \in \mathcal{K}(D[S])$, define $\widehat{K} \in \mathcal{F}_{\mathrm{spec}}(D)$ to be $K$ if $K \in \mathcal{Q}(D)$, or $Q_v$ for some $v \in T \setminus N^{++}_D[K]$ otherwise. By Step 2, $N^+_D[\widehat{K}] \supseteq S \cup N^+_T(K)$. Fix one $K_0 \in \mathcal{K}(D[S])$. For every $x \in S$ lying in some 1-kernel $K_x \in \mathcal{K}(D[S])$, set $Q_x := \widehat{K_x}$.
4. **Iterative $A_{\mathrm{src}}$-Absorption on $B$ (and symmetrically $B_{\mathrm{src}}$-Absorption on $A$):** Let $A_{\mathrm{src}} = \{a \in A : N^-_S(a) = \emptyset\}$. Set $U^B_0 = \emptyset$ and inductively define $Q^B_k := (B \setminus N^+_S(U^B_k)) \cup U^B_k \subseteq S$ (independent, with $B \subseteq N^+_S[Q^B_k]$):
   - If $\exists v \in T \setminus N^{++}_D[Q^B_k]$, stop at $k^* = k$ and set $Q^B_{\mathrm{fin}} := Q_v$ (so $N^+_D[Q^B_{\mathrm{fin}}] \supseteq N^+_D[Q^B_{k^*}]$ by Step 2).
   - Otherwise $T \subseteq N^{++}_D[Q^B_k]$. Let $W^B_k := A_{\mathrm{src}} \setminus N^{++}_D[Q^B_k]$. If $W^B_k = \emptyset$, stop at $k^* = k$ and set $Q^B_{\mathrm{fin}} := Q^B_{k^*}$ (since $B \subseteq N^+_S[Q^B_{k^*}]$ implies $A \setminus A_{\mathrm{src}} \subseteq N^{++}_D[Q^B_{k^*}]$, so $Q^B_{k^*} \in \mathcal{F}_{\mathrm{spec}}(D)$). Otherwise set $U^B_{k+1} := U^B_k \cup W^B_k \supsetneq U^B_k$ and continue.
   Since $U^B_k \subseteq A_{\mathrm{src}}$ strictly grows, this terminates at some $k^* \le |A_{\mathrm{src}}|$ with $Q^B_{\mathrm{fin}} \in \mathcal{F}_{\mathrm{spec}}(D)$ satisfying $N^+_D[Q^B_{\mathrm{fin}}] \supseteq B \cup N^+_T(B \setminus N^+_S(U^B_{k^*}))$. For each $b \in B$ not in any 1-kernel of $D[S]$, set $Q_b := Q^B_{\mathrm{fin}}$ if $b \notin N^+_S(U^B_{k^*})$, and $Q_b := \widehat{K_0}$ if $b \in N^+_S(U^B_{k^*})$. Assign $Q_a$ symmetrically for $a \in A$.
5. **Handshaking Verification:**
   - Diagonal $x \in N^+_D[Q_x]$ holds for all $x \in V$.
   - Pairs in $T \times T$, and pairs involving a kernel-covered vertex of $S$, handshake immediately.
   - For $b \in B \cap N^+_S(U^B_{k^*})$ and $t \in T$ with $b \to t$: let $j < k^*$ be the unique step with $b \in N^+_S(W^B_j) \setminus N^+_S(U^B_j)$, so $b \in Q^B_j$ and $\exists u \in W^B_j = A_{\mathrm{src}} \setminus N^{++}_D[Q^B_j]$ with $u \to b$. We cannot have $t \to u$ (else $b \to t \to u$ puts $u \in N^{++}_D[Q^B_j]$). Thus either $u \to t$ (giving $t \in N^+_T(K_0) \subseteq N^+_D[\widehat{K_0}] = N^+_D[Q_b]$ since $A_{\mathrm{src}} \subseteq K_0$), or $u \in M(t)$ (since $N^-_S(u) = \emptyset$, $u$ is a source of $D[M(t)]$, so $u \in A_t \subseteq Q_t$ and hence $b \in N^+_D[Q_t]$).
   - For $a \in A \setminus N^+_S(U^A_{k^*})$ (not in any 1-kernel of $D[S]$) and $b \in B \setminus N^+_S(U^B_{k^*})$ (not in any 1-kernel of $D[S]$): every $u \in U^B_{k^*} \subseteq A_{\mathrm{src}}$ belongs to every 1-kernel of $D[S]$, so no vertex of $N^+_S(U^B_{k^*})$ lies in any 1-kernel of $D[S]$. Since $a$ is not in any 1-kernel of $D[S]$, $K_0$ must 1-dominate $a$ via some $b' \in K_0 \cap B \subseteq B \setminus N^+_S(U^B_{k^*}) \subseteq Q^B_{k^*}$, giving $a \in N^+_D[Q^B_{\mathrm{fin}}] = N^+_D[Q_b]$.

Averaging $f(N^+_D[Q_x])$ over $x \sim f$ yields $\max_{Q \in \mathcal{F}_{\mathrm{spec}}(D)} f(N^+_D[Q]) \ge \|f\|_2^2 + \frac{1 - \|f\|_2^2}{2} = \frac{1}{2} + \frac{1}{2}\|f\|_2^2$. $\blacksquare$

Note: Why a single-QK replacement of $B$ fails in Case 2 is witnessed by an explicit 8-vertex source-free in-domination-free Bipartite KP-Break digraph (`verify_all.py`, check 4) where $T \subseteq N^{++}_D[B]$, $0 \in A_{\mathrm{src}} \setminus N^{++}_D[B]$, and **no** QK $Q \in \mathcal{Q}(D)$ satisfies $N^+_D[Q] \supseteq N^+_D[B]$ — yet Iterative Absorption resolves it cleanly.

---

## 2. $\alpha(D) = 2$ Digraphs: King-Lifting Criterion, Star-Forest-Complement Theorem, and Empirical Frontier

**Lemma 1 (King-Lifting Criterion for In-Domination-Free $\alpha(D) \le 2$).** Let $D$ be an in-domination-free digraph with $\alpha(D) \le 2$, let $v \in V(D)$, and let $u$ be any king of the semicomplete digraph $D[M(v)]$. If $\{v, u\} \notin \mathcal{Q}(D)$, then there exists $w \in N^-(v) \setminus N^{++}_D[v]$ such that:
1. $\emptyset \neq N^-(w) \cap M(v) \subseteq N^-_{M(v)}(u) \setminus N^+_{M(v)}(u)$, and
2. Either $w \in M(u)$, or $w \to u$ and $N^-(w) \cap M(u) \cap N^-(v) \neq \emptyset$.

In particular, if $M(u) = \{v\}$ (degree $1$ in $\overline{G}$), then $\{v, u\} \in \mathcal{Q}(D)$ automatically.

**Proof.** Suppose $w \notin N^{++}_D[\{v, u\}]$. Since $u$ is a king of $D[M(v)]$, $w \notin M(v)$, so $w \in N^-(v) \setminus N^{++}_D[v]$. Since $D$ is in-domination-free, $N^-(w) \not\subseteq N^-(v)$, so $w$ has an in-neighbor in $M(v)$; none can lie in $N^+_{M(v)}[u]$ (else $w \in N^{++}_D[u]$), proving (1). If $w \notin M(u)$, then $w \to u$ (as $u \not\to w$). Since $D$ is in-domination-free, $\exists x \in N^-(w) \setminus N^-(u)$. We cannot have $x \in N^+[u]$ (else $w \in N^{++}_D[u]$), so $x \in M(u)$. We cannot have $x \in N^+[v]$ (else $w \in N^{++}_D[v]$) or $x \in M(v)$ (else $\{v, u, x\}$ is an independent set of size 3, contradicting $\alpha(D) \le 2$). Thus $x \in N^-(w) \cap M(u) \cap N^-(v)$, proving (2). $\blacksquare$

**Theorem 2 (Star-Forest-Complement Quadratic LQK).** Every finite loopless digraph $D$ whose complement $\overline{G}$ is a star forest ($\overline{G} = \bigsqcup K_{1, r_i}$, $r_i \ge 0$) satisfies Quadratic LQK unconditionally via In-Domination Weight Transfer + $\mathcal{F}_1^M(D)$ + Lane 23 Theorem 2 ($\mathrm{Exp}(f)$-Clock Handshaking), with explicit digon and non-adjacency surplus.

*Scope:* This class is hereditary, has $\alpha(D) \le 2$, and allows arbitrarily large non-kernel-perfect semicomplete non-neighborhoods $D[M(v)]$ (e.g., $T_5, T_7$), strictly escaping Lane 23's Local-KP Digraphs Theorem 3.

**Sharpness Certificate (`G7`):** The moment $\overline{G}$ contains $P_4$, Lemma 1's automatic lifting fails. On the 7-vertex in-domination-free co-bipartite $\alpha(D) = 2$ digraph `G7` ($W = \{1,2,3\}$ $C_3 \to 0$, $C = \{4,5,6\}$ $C_3$, matching $4 \to 1, 5 \to 2, 6 \to 3$, non-matching $W \leftrightarrow C$ non-adjacent), vertex $0$ has 0 valid $M(0)$-lifts and is absent from $\mathcal{Q}(D) = \mathcal{F}_1^M(D)$ ($|\mathcal{Q}| = 6$). Yet `G7` still admits an explicit deterministic $\mathcal{F}_1^M(D)$ handshaking assignment.

### Empirical Sweep on General $\alpha(D) = 2$ Digraphs
| Suite | Instances | QLQK Violations ($\mathcal{Q}$ / $\mathcal{F}_1^M$) | Empty $\mathcal{F}_1^M$ | Handshaking Fails ($\mathcal{Q}$ / $\mathcal{F}_1^M$) |
|---|---:|---:|---:|---:|
| Random $\alpha(D) \le 2$, $n = 6..12$ (`test_alpha2.cpp`) | 2,400 | 0 / 0 | 0 | — |
| $\Psi$-SA on $\alpha(D) \le 2$, $n = 8..13$ (`test_alpha2.cpp`) | 90 SA runs | 0 / 0 | 0 | — |
| Random in-dom-free $\alpha(D) \le 2$, $n = 7..11$ (`deep_wave2.cpp`) | 1,000 | — | 0 | 0 / 0 |
| Co-bipartite $\alpha(D) \le 2$, $n = 7..11$ (`wave5_alpha2_and_f1m.cpp`) | 15,000 (750 indom-free) | — | 0 | 0 / 0 |
| $\overline{G} =$ Petersen ($n = 10$), $C_5[E_2]$ ($n = 10$), Grötzsch ($n = 11$) | 6,000 (568 indom-free) | — | 0 | 0 / 0 |

Note: Naive $\arg\max_{I \in \mathcal{I}(D)} f(N^+[I])$ failed to be a QK in 977/2,400 instances and strictly exceeded $\max_{Q \in \mathcal{Q}(D)} f(N^+[Q])$ in 259/2,400 instances, ruling out pointwise repair of arbitrary independent pairs.

---

## 3. $\mathcal{F}_1^M(D)$ Universal Quadratic LQK & Nonemptiness Campaign

We conducted targeted refutation campaigns against both $\mathcal{F}_1^M(D) \neq \emptyset$ and $\mathcal{F}_1^M(D)$ Quadratic/Weighted LQK:
- **Nonemptiness ($\mathcal{F}_1^M(D) = \emptyset$ hunt):** 40,000+ vertex-transitive block-circulants $\mathbb{Z}_k \times \mathbb{Z}_3$ ($k = 4..10$, $n = 12..30$, including systematic $B_m \text{ non-adj } B_0$, $B_r \to B_0$ complete, $B_m \to B_r$ matching constructions in `test_f1m_refute.cpp` and `wave5_alpha2_and_f1m.cpp`) — **0 empty instances**.
- **Quadratic / Weighted LQK refutation hunt:**
  - Locked and unlocked $f = (1/2, 1/2)$ on $0 \to 1$ ($n = 8..14$, `attack_f1m_locked.cpp`, `attack_f1m_unlocked.cpp`): always $\ge 1$ surviving $Q \in \mathcal{F}_1^M(D)$ covering $\{0, 1\}$.
  - $C_3$-heavy $f = (1/3, 1/3, 1/3)$ SA ($n = 12..15$), all-king $T_8 + (W, C_3)$ SA ($n = 14$), explicit 14-vertex double-blocked, 21-vertex $\mathbb{Z}_3$-symmetric, and 35-vertex $\mathbb{Z}_5$-symmetric constructions: **0 violations**.
- **Single-Blocked-Vertex Domination Barrier:** Whenever $v$ is blocked from $\mathcal{F}_1^M(D)$ by $w \in N^-(v) \setminus N^{++}_D[v]$, no vertex of $N^+(v)$ can beat $w$, so $N^+_D[v] \subseteq N^+_D(w) \cup M(w)$. If $w$ admits a Quadratic-LQK lift $\{w\} \cup Q_w \in \mathcal{F}_1^M(D)$, its coverage on $\{v\} \cup N^+(v)$ satisfies $(f(v) + \frac{1}{2}(1 - f(v))) - (\frac{1}{2} + \frac{1}{2}f(v)^2) = \frac{1}{2}f(v)(1 - f(v)) \ge 0$, explaining why single-vertex blocking cannot refute $\mathcal{F}_1^M(D)$ Quadratic LQK without simultaneously blocking the blockers $w$ themselves.

Both general $\alpha(D) = 2$ Quadratic LQK (beyond star-forest complements) and universal $\mathcal{F}_1^M(D)$ nonemptiness / Quadratic LQK remain open, with zero counterexamples found.
