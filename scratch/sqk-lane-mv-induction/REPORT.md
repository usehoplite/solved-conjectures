# Refutation of Black-Box Modified-Weight $M(v)$-Induction for Weighted LQK / SQK

## Executive Summary

We **refute** the sharp positive lead from Lane 4 (**Black-Box Modified-Weight $M(v)$-Induction**), as well as the stronger structural hypothesis **(H1)** and the empirical $\min_v \mathrm{val}_{M(v)}(\mathcal{B}_v^{M(v)}) = 0$ pattern observed for $n \le 13$:

1. **Exact Refutation of Black-Box Modified-Weight $M(v)$-Induction (for ALL $f \ge 0$ simultaneously):**
   On the 18-vertex oriented circulant $D = C_{18}(\{1, 3, 4, 7\})$ (oriented, 4-regular, strongly connected, vertex-transitive, king-free, source-free, sink-free, in-domination-free), at **every** vertex $v \in V(D)$ there exist **two** quasi-kernels $Q'_1(v), Q'_2(v) \in \mathcal{Q}(D[M(v)])$ such that:
   - neither $\{v\} \cup Q'_1(v)$ nor $\{v\} \cup Q'_2(v)$ is a quasi-kernel of $D$ (purely **Type-1** failure, independent of the weight function $f$), yet
   - $N_{M(v)}^+[Q'_1(v)] \cup N_{M(v)}^+[Q'_2(v)] = M(v)$ with nonempty intersection.

   Hence, for **every** nonnegative weight $f : V(D) \to \mathbb{R}_{\ge 0}$ (including $f \equiv \mathbf{1}$), **every** vertex $v \in V(D)$, and **every** modified nonnegative weight $g_v : M(v) \to \mathbb{R}_{\ge 0}$, at least one of $Q'_1(v), Q'_2(v)$ is $g_v$-WLQK-good (and strictly $> g_v(M(v))/2$ whenever $g_v > 0$), yet fails to extend to a quasi-kernel $\{v\} \cup Q'$ of $D$. Equivalently,
   $$\min_{v \in V(D)} \mathrm{val}_{M(v)}(\mathcal{B}_v^{M(v)}(D, f)) \ge \min_{v \in V(D)} \mathrm{val}_{M(v)}(\mathcal{B}_v^{\mathrm{Type\,1}}(D)) = \frac{1}{2} \qquad \forall f \ge 0.$$
   In particular, **no black-box modified-weight $M(v)$-induction** (single-vertex or averaged over $v$) using the direct extension $Q' \mapsto \{v\} \cup Q'$ can prove Weighted LQK or SQK.

2. **Why Lane 4 Saw $\min_v = 0$ for $n \le 13$, and Exact Thresholds on Circulants:**
   - For **all** general circulants $C_n(S)$ with $n \in \{5, \dots, 15\}$ (including bidirected arcs), $\mathrm{val}_{M(0)}(\mathcal{B}_0^{M(0)}(D, \mathbf{1})) = 0$.
   - At **$n = 17$**, oriented circulants first break $\min_v = 0$: 16 oriented circulants (canonical representative $C_{17}(\{1, 2, 4\})$) have $\mathrm{val}_{M(v)}(\mathcal{B}_v^{\mathrm{Type\,1}}) = 1/3$ at every vertex.
   - At **$n = 18$**, oriented circulants first hit the $1/2$ barrier: 6 oriented circulants — forming a **single multiplier orbit** under $(\mathbb{Z}/18\mathbb{Z})^\times$ with canonical representative $C_{18}(\{1, 3, 4, 7\})$ — have $\mathrm{val}_{M(v)}(\mathcal{B}_v^{\mathrm{Type\,1}}) = 1/2$ at every vertex.
   - At **$n = 20$**, 44 oriented circulants ($d^+ \ge 3$) hit $\mathrm{val}_{M(v)} = 1/2$, including the **3-regular** oriented circulant $C_{20}(\{1, 4, 17\})$.

3. **Type-2 vs. Type-1 Mathematical Decomposition & Refutation of (H1):**
   - **Type-2 bad QKs alone can never cause a barrier:** By the handshaking identity $\sum_v f(v)\bigl(f(N_D^+[v]) - f(N_D^-(v) \setminus N_D^+(v))\bigr) = \sum_v f(v)^2 + \sum_{u \leftrightarrow v} f(u)f(v) > 0$, every $(D, f)$ has a vertex $v$ with $f(N_D^+[v]) > f(N_D^-(v) \setminus N_D^+(v))$. At any such $v$, choosing $g_v = f|_{M(v)}$ forces every Type-2 bad $Q'$ ($f(N_D^+[\{v\} \cup Q']) < f(V)/2$) to satisfy $g_v(N_{M(v)}^+[Q']) < g_v(M(v))/2$, so $\mathrm{val}_{M(v)}(\mathcal{B}_v^{\mathrm{Type\,2}}) < 1/2$ **always**.
   - **Hypothesis (H1) fails already at $n = 6$:** On the directed 6-cycle $C_6(\{1\})$ with $f \equiv 1$, every vertex $v$ satisfies $|N^+[v]| = 2 > 1 = |N^-(v) \setminus N^+(v)|$, yet $Q' = \{v+2\} \in \mathcal{Q}(D[M(v)])$ fails to 2-dominate $v-1$ in $D$, so $\mathcal{B}_v^{\mathrm{Type\,1}} \neq \emptyset$ at every $v$. (However, on $C_6(\{1\})$, $N_{M(v)}^+[\{v+2\}] = \{v+2, v+3\}$ misses $v+4 \in M(v)$, so $\mathrm{val}_{M(v)} = 0$.)
   - Thus the **sole** obstruction to black-box $M(v)$-induction is Type-1 failure ($\{v\} \cup Q' \notin \mathcal{Q}(D)$), which remains sparse enough to leave some vertex of $M(v)$ uncovered on all circulants through $n = 15$, covers $M(v)$ with value $1/3$ at $n = 17$, and reaches value $1/2$ at $n = 18$.

---

## Explicit Proof of the $C_{18}(\{1, 3, 4, 7\})$ Counterexample

Let $D = C_{18}(\{1, 3, 4, 7\})$ on $V(D) = \mathbb{Z}/18\mathbb{Z}$, with arc $u \to u + s \pmod{18}$ for $s \in \{1, 3, 4, 7\}$.

- **Structure:** Since $\{1, 3, 4, 7\} \cap \{-1, -3, -4, -7\} = \emptyset$, $D$ is an **oriented** 4-regular vertex-transitive digraph. Since $1 \in S$, $D$ is strongly connected, source-free, and sink-free. Moreover $|N_D^{++}[0]| = 12 < 18$ (king-free), and no two vertices satisfy $N_D^-[u] \subseteq N_D^-[v]$ (in-domination-free).
- **Neighborhoods of $v = 0$:**
  - $N_D^+[0] = \{0, 1, 3, 4, 7\}$,
  - $N_D^-(0) = \{11, 14, 15, 17\}$,
  - $M(0) = V(D) \setminus (N_D^+[0] \cup N_D^-(0)) = \{2, 5, 6, 8, 9, 10, 12, 13, 16\}$ (size 9).
- **All quasi-kernels of $D[M(0)]$:** Exhaustive $2^9$ search finds 14 quasi-kernels of $D[M(0)]$, of which 3 are Type-1 bad ($\{0\} \cup Q' \notin \mathcal{Q}(D)$):
  1. $Q'_1 = \{2, 8\}$:
     - Independent in $D[M(0)]$ (differences $\pm 6 \notin S$).
     - $N_{M(0)}^+[Q'_1] = \{2, 5, 6, 8, 9, 12\}$; one further step in $M(0)$ reaches $10$ ($6+4$), $13$ ($9+4$), $16$ ($9+7$), so $Q'_1 \in \mathcal{Q}(D[M(0)])$.
     - In $D$, $\{0, 2, 8\}$ has $N_D^+[\{0, 2, 8\}] = \{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15\}$. None of these has an arc to $17$ (since $N_D^-(17) = \{10, 13, 14, 16\}$ is disjoint from $N_D^+[\{0, 2, 8\}]$). Thus $17 \notin N_D^{++}[\{0, 2, 8\}]$, so $\{0\} \cup Q'_1 \notin \mathcal{Q}(D)$.
  2. $Q'_2 = \{6, 16\}$:
     - Independent in $D[M(0)]$ (differences $10, 8 \notin S$).
     - $N_{M(0)}^+[Q'_2] = \{2, 5, 6, 9, 10, 13, 16\}$; one further step in $M(0)$ reaches $8$ ($5+3$), $12$ ($5+7$), so $Q'_2 \in \mathcal{Q}(D[M(0)])$.
     - In $D$, $\{0, 6, 16\}$ has $N_D^+[\{0, 6, 16\}] = \{0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 16, 17\}$. None of these has an arc to $15$ (since $N_D^-(15) = \{8, 11, 12, 14\}$ is disjoint from $N_D^+[\{0, 6, 16\}]$). Thus $15 \notin N_D^{++}[\{0, 6, 16\}]$, so $\{0\} \cup Q'_2 \notin \mathcal{Q}(D)$.
  3. $Q'_3 = \{2\}$ (misses $\{15, 17\}$; $N_{M(0)}^+[Q'_3] = \{2, 5, 6, 9\} = N_{M(0)}^+[Q'_1] \cap N_{M(0)}^+[Q'_2]$).
- **Exact value $= 1/2$:**
  - *Lower bound ($\ge 1/2$):* $N_{M(0)}^+[Q'_1] \cup N_{M(0)}^+[Q'_2] = \{2, 5, 6, 8, 9, 12\} \cup \{2, 5, 6, 9, 10, 13, 16\} = M(0)$. Putting $\mu(Q'_1) = \mu(Q'_2) = 1/2$ covers every $u \in M(0)$ with probability $\ge 1/2$ (and strictly $> 1/2$ on $\{2, 5, 6, 9\}$).
  - *Upper bound ($\le 1/2$):* Putting $g_0(8) = g_0(10) = 1/2$ (0 elsewhere) gives $g_0(N_{M(0)}^+[Q']) \le 1/2$ for all $Q' \in \{Q'_1, Q'_2, Q'_3\}$.
  - By $\mathbb{Z}_{18}$-transitivity, the identical certificate holds at all 18 vertices $v \in V(D)$, for **every** $f \ge 0$.

---

## Summary of Computational Sweeps

| Family tested | Scope | $\min_v > 0$ | $\min_v \ge 1/2$ | Max $\min_v \mathrm{val}_{M(v)}$ |
|---|---:|---:|---:|---:|
| All circulants $C_n(S)$ ($f = \mathbf{1}$) | $n = 5\text{--}15$ ($32{,}720$ graphs) | 0 | 0 | $0$ |
| Oriented circulants $C_n(S)$ ($f = \mathbf{1}$) | $n = 16$ ($2{,}187$ graphs) | 0 | 0 | $0$ |
| Oriented circulants $C_n(S)$ ($f = \mathbf{1}$) | $n = 17$ ($6{,}561$ graphs) | 16 | 0 | $1/3$ ($C_{17}(\{1,2,4\})$) |
| Oriented circulants $C_n(S)$ ($f = \mathbf{1}$, $d^+ \ge 2$) | $n = 18$ ($6{,}544$ graphs) | 12 | **6** | **$1/2$** ($C_{18}(\{1,3,4,7\})$) |
| Oriented circulants $C_n(S)$ ($f = \mathbf{1}$, $d^+ \ge 2$) | $n = 19$ ($19{,}664$ graphs) | 18 | 0 | $1/3$ ($C_{19}(\{1,2,4\})$) |
| Oriented circulants $C_n(S)$ ($f = \mathbf{1}$, $d^+ \ge 3$) | $n = 20$ ($19{,}421$ graphs) | 124 | **44** | **$1/2$** ($C_{20}(\{1,4,17\})$) |
| Lexicographic products & named ($f = \mathbf{1}$) | $C_5[C_3], C_5[T_3], C_5[E_3], C_7(1,2)[C_3], C_5[C_5], \text{Paley}_{17}$, etc. | 0 | 0 | $0$ |
| Smooth-guided SA (unweighted $n=6\text{--}14$, weighted $n=5\text{--}12$) | $>10^6$ steps | 0 | 0 | $0$ |

---

## Implications for SQK / Weighted LQK Strategy

- **Both** black-box modified-weight inductions — on $H_v = D - N_D^+[v]$ (refuted by Lane 4 on $C_{11}(\{1,3,4,5\})$) and on $M(v) = V(D) \setminus (N_D^+[v] \cup N_D^-(v))$ (refuted here on $C_{18}(\{1,3,4,7\})$ for all $f \ge 0$) — are **provably false** as universal proof routes.
- Any $M(v)$-based induction must either **repair** Type-1 failures (instead of requiring $\{v\} \cup Q' \in \mathcal{Q}(D)$ verbatim — note that in $C_{18}(\{1,3,4,7\})$, $Q'_1$ and $Q'_2$ each miss only a single vertex in $N_D^-(0)$), or exploit a **non-black-box** structural invariant of $Q' \in \mathcal{Q}(D[M(v)])$ (e.g., choosing $Q'$ with controlled interaction with $N_D^-(v)$, rather than relying solely on a modified weight $g_v$ on $M(v)$).

## Reproducibility

Run `python3 scratch/sqk-lane-mv-induction/verify_all_claims.py` (zero external dependencies, exact brute-force enumeration and exact verification at all vertices) to reproduce all four claims above. Supporting C++ search code is in `mv_solver.cpp`, `mv_adversarial.cpp`, `inspect_n17.cpp`, and `check_circ_details.cpp`.
