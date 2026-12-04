# Fractional Small Quasi-Kernel: 3-Colorable Disjoint QKs & Simultaneous FSQK + WLQK

All scripts and exact `Fraction` verifiers live in `scratch/sqk-lane-fsqk-3col-sim/`. No Lean files were modified.

## 1. Proved Theorems

### Theorem 1 (Weighted LQK for All 2-Kernel-Perfect / 4-Colorable Digraphs)
Let $H = (V, A)$ be any finite source-free digraph whose vertex set partitions as $V = V_1 \sqcup V_2$ with $H[V_1]$ and $H[V_2]$ kernel-perfect (in particular, every 4-colorable or 3-colorable source-free digraph). Then for every nonnegative weight function $g : V \to \mathbb{R}_{\ge 0}$,
$$\max_{S \in \mathcal{Q}(H)} g(N^+_H[S]) \ge \frac{1}{2} g(V), \qquad\text{equivalently}\qquad \mathrm{val}_{\mathrm{WLQK}}(H) \ge \frac{1}{2}.$$

**Proof.** By density of rationals and scaling, assume $g : V \to \mathbb{Z}_{\ge 0}$ with $N = \sum_{v \in V} g(v) > 0$. For an integer $M \ge 1$, form $D_M$ from $H$ by attaching to each $v \in V$ a set $L_v$ of $M \cdot g(v)$ private sinks ($v \to \ell$ for all $\ell \in L_v$). Then:
1. $D_M$ is source-free (since $H$ is source-free and every $\ell \in L_v$ has in-neighbor $v$).
2. $D_M$ is 2-kernel-perfect: partition $V(D_M) = (V_1 \cup \bigcup_v L_v) \sqcup V_2$. Adding sinks with no outgoing arcs to a kernel-perfect digraph $H[V_1]$ preserves kernel-perfection (for any induced $F$, take a kernel $K$ of $F \cap V_1$ and add all sinks in $F \setminus N^+_F(K)$).
3. By Kostochka–Luo–Shan (2022, Theorem 10), $D_M$ admits a quasi-kernel $\tilde{Q}$ of size $|\tilde{Q}| \le |V(D_M)| / 2 = (|V(H)| + M N) / 2$.
4. Let $S = \tilde{Q} \cap V(H)$. Since sinks have out-degree $0$, $S \in \mathcal{Q}(H)$. For every $v \notin N^+_H[S]$, no vertex of $L_v$ lies within distance $2$ of $S$, forcing $L_v \subseteq \tilde{Q}$. Hence $M \cdot g(V \setminus N^+_H[S]) \le |\tilde{Q}| \le (|V(H)| + M N)/2$. Dividing by $M$ and letting $M \to \infty$ gives $g(N^+_H[S]) \ge \frac{1}{2} g(V)$. $\square$

### Theorem 2 (Simultaneous FSQK + WLQK for All Source-Free Semicomplete-plus-Sinks Digraphs)
Let $H = (T \sqcup S, A)$ be any finite source-free digraph with $H[T]$ semicomplete and $S$ an independent set of sinks. Then $\mathrm{val}_{\mathrm{FSQK}}(H^+) \le 1/2$, i.e., there exists $\mu \in \Delta(\mathcal{Q}(H))$ simultaneously satisfying
$$\Pr_{Q \sim \mu}[v \in Q] \le \frac{1}{2} \quad\text{and}\quad \Pr_{Q \sim \mu}[v \in N^+_H[Q]] \ge \frac{1}{2} \qquad \forall v \in V(H).$$
*(Note: $H^+$ has paths of length $2$ out of $T$ through $S$ to $\{l_s\}$, strictly extending Lane 21's Semicomplete-plus-Sinks theorem.)*

**Proof.** Since $S$ has no outgoing arcs and $H$ is source-free, $H[T]$ is source-free and every $s \in S$ has some in-neighbor $u_s \in T$. We first choose $\pi \in \Delta(T)$ supported on kings of $H[T]$ with $\pi_v \le 1/2$ and $\Pr_{t \sim \pi}[v \in N^+_T[t]] \ge 1/2$ for all $v \in T$:
- If some $v \in T$ has no strict in-neighbor in $T$, then $N^+_T[v] = T$; since $H[T]$ is source-free, $v$ has some in-neighbor $u \in T$ ($u \leftrightarrow v$), which is also a king of $T$ ($u \to v \to T$). Take $\pi = \frac{1}{2}\delta_v + \frac{1}{2}\delta_u$.
- Otherwise, every $v \in T$ has a strict in-neighbor in $T$. Let $M_{t,v} = +1$ if $t \to v$ strictly, $-1$ if $v \to t$ strictly, and $0$ otherwise. Since $M$ is skew-symmetric, there exists $\pi \in \Delta(T)$ with $\sum_t \pi_t M_{t,v} \ge 0$ for all $v \in T$. Then $\Pr_{t \sim \pi}[v \in N^+_T[t]] = \frac{1 + \pi(D_v) + \sum_t \pi_t M_{t,v}}{2} \ge \frac{1}{2}$ (where $D_v = \{t : t = v \text{ or } t \leftrightarrow v\}$), $\pi_v \le 1/2$ (if $\pi_v > 1/2$ and $u \to v$ strictly then $\sum_t \pi_t M_{t,u} \le 1 - 2\pi_v < 0$), and every $t \in \mathrm{supp}(\pi)$ is a king of $H[T]$ (by complementary slackness: if $v$ were at distance $\ge 3$ from $t$, then $M_{w,v} \le M_{w,t}$ for all $w$ with strict inequality at $w = t$, giving $\sum_w \pi_w M_{w,v} < 0$).

Now draw $t \sim \pi$, and for each sink $s \in S$ partition $T = A_s \sqcup B_s \sqcup C_s$:
- $A_s = \{t \in T : t \to s\}$ (neither $s$ nor $l_s$ is forced: $s \notin Q, s \in N^+_H[Q]$),
- $B_s = \{t \in T \setminus A_s : s \in N^{++}_H(t)\}$ (since $s$ is a sink with no arc from $t$, both $s \notin Q$ and $s \in Q$ yield valid quasi-kernels of $H$),
- $C_s = T \setminus (A_s \cup B_s)$ ($s$ must be included in $Q$: $s \in Q, s \in N^+_H[Q]$).

Since $N^-_T[u_s] \subseteq A_s \cup B_s$, we have $\Pr[C_s] = 1 - \Pr[A_s] - \Pr[B_s] \le 1 - \Pr[t \in N^-_T[u_s]] \le 1/2$. When $t \in B_s$, include $s \in Q$ independently with probability $p_s = 0$ if $\Pr[B_s] \le 1/2$, and $p_s = (\Pr[B_s] - 1/2)/\Pr[B_s] \in (0, 1)$ otherwise. Then:
- $\Pr[s \notin N^+_H[Q]] = (1 - p_s)\Pr[B_s] \le 1/2$,
- $\Pr[s \in Q] = \Pr[C_s] + p_s \Pr[B_s]$ equals $\Pr[C_s] \le 1/2$ when $p_s = 0$, and equals $1 - \Pr[A_s] - 1/2 = 1/2 - \Pr[A_s] \le 1/2$ when $p_s > 0$.

All vertices of $T$ and $S$ simultaneously satisfy $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+_H[Q]] \ge 1/2$. $\square$

### Exact Characterization of Two Disjoint QKs in $H^+$
For any source-free $H$, $H^+$ admits two disjoint quasi-kernels if and only if there exist $S_1, S_2 \in \mathcal{Q}(H)$ (not necessarily inclusion-minimal in $H$!) such that $S_1 \cap S_2 = \emptyset$ and $N^+_H[S_1] \cup N^+_H[S_2] = V(H)$. Crucially, non-minimal $S \in \mathcal{Q}(H)$ can produce inclusion-minimal $Q_S = S \cup \{l_v : v \notin N^+_H[S]\} \in \mathcal{Q}(H^+)$ because adding a vertex $v$ to $S$ removes $l_v$ from $Q_S$.

## 2. Exact `Fraction` Refutations

### Refutation 1: Canonical Bipartite-Kernel Families $\mathcal{F}_1^{\text{all}} \cup \mathcal{F}_2^{\text{all}}$ Fail at $n = 9$ (Exact $\mathrm{val} = 2/3$)
On the 9-vertex oriented 3-colorable source-free digraph ($c(i) = i \bmod 3$):
- Arcs: $0 \to 1$, $1 \to \{2,6\}$, $2 \to 3$, $3 \to \{1,5,7,8\}$, $4 \to \{2,3\}$, $5 \to \{1,4\}$, $6 \to \{5,7\}$, $7 \to 5$, $8 \to 0$.
- Both the 12-class extremal bipartite-kernel family $F_1 \cup F_2$ and the **full** union of all bipartite kernels $\mathcal{F}_1^{\text{all}} \cup \mathcal{F}_2^{\text{all}} = \bigcup_i \mathcal{K}(D - C_i) \cup \bigcup_i \{K \cup (C_i \setminus N^+(K)) : K \in \mathcal{K}(D - N^+[C_i])\}$ collapse to just $3$ distinct quasi-kernels with **0 disjoint pairs** and exact $\mathrm{val}_{\mathrm{FSQK}} = 2/3 > 1/2$.
- Meanwhile, full $\mathcal{Q}(D)$ has 11 minimal QKs, **24 disjoint pairs**, and exact $\mathrm{val}_{\mathrm{FSQK}}(D) = 1/3$.
- Likewise, the sequential bipartite construction $Q_1 \in \mathcal{K}(D[C_i \cup C_j])$, $Q_2 = K \cup (C_k \setminus N^+(K))$ for $K \in \mathcal{K}((D - Q_1) - N^+[C_k])$ fails frequently already at $n = 9$ (`test_3col_constructions.cpp`).

### Refutation 2: No Universal Positive Quadratic Strengthening of Simultaneous FSQK + WLQK
In the dual inequality $\max_{S \in \mathcal{Q}(H)} (g(N^+_H[S]) - f(S)) \ge \frac{g(V) - f(V)}{2}$, no universal $+ c \cdot f(V) g(V)$ or $+ c \sum_v f(v) g(v)$ ($c > 0$) holds:
- **4-vertex source-free $H_4$:** $0 \leftrightarrow 1$, $0 \to 2$, $1 \to 2$, $2 \to 3$, with $f(3) = g(3) = 1/2$ (and $0$ elsewhere).
- **5-vertex oriented source-free $H_5$:** $0 \to 1 \to 2 \to 0$, $\{0,1,2\} \to 3 \to 4$, with $f(4) = g(4) = 1/2$ (and $0$ elsewhere).
In both graphs, the unique in-neighbor of the sink is never in any $S \in \mathcal{Q}(H)$, so $\mathrm{sink} \in N^+_H[S] \iff \mathrm{sink} \in S$. Thus $g(N^+_H[S]) - f(S) = 0 = \frac{g(V) - f(V)}{2}$ identically for every $S \in \mathcal{Q}(H)$, while $f(V) g(V) = \sum_v f(v) g(v) = 1/4 > 0$.

### Obstruction Analysis for Weighted KLS / 2-Kernel-Perfect FSQK
While KLS Theorem 10 lifts cleanly to **Weighted LQK** (Theorem 1) via private-sink blow-ups, lifting it to **Weighted SQK** ($\mathrm{val}_{\mathrm{FSQK}} \le 1/2$) encounters two exact barriers:
1. Independent-set blow-ups $D[w]$ preserve 2-kernel-perfection, but a quasi-kernel $\tilde{Q}$ of $D[w]$ can take $1 \le |\tilde{Q} \cap I_v| < w(v)$ copies whenever $v \in N^{++}_D(Q)$ (which happens for $M_1$-vertices in Lemma 5's second QK).
2. Replacing a vertex weight $f(v)$ with a sink-forcing 3-cycle gadget ($v \to a_v \to c_v \to v$, $c_v \to B_v$) forces $B_v \subseteq \tilde{Q}$ whenever $v \in \tilde{Q}$, but the arc $c_v \to v$ leaks domination back into $H$ when $c_v \in \tilde{Q}$.

## 3. Computational & Adversarial Stress-Test Summary (0 Violations)

All checks are reproduced by the C++17 programs and `verify_all.py`:
- **3-Colorable Circulants (`test_deep_sweep.cpp`):** All 356 oriented 3-colorable circulants $C_{3m}(J)$ ($3m \in \{6, 9, 12, 15\}$) and all 356 private-sink extensions $C_{3m}(J)^+$ (up to $n = 30$) admit two disjoint QKs (`no_disj_D = 0`, `no_disj_H+ = 0`).
- **3-Colorable & 4-Colorable SA (`test_3col_full.cpp`, `test_3col_4col_sa.cpp`, `test_ground_truth.cpp`, `test_deep_sweep.cpp`):** Across balanced and unbalanced 3-colorable $D$ ($n = 7..14$, oriented & with 2-cycles), 3-colorable $H^+$ ($n_H = 6..12$, up to 24 vertices), and 4-colorable $D$ & $H^+$ ($n = 7..12$, oriented & with 2-cycles): **0** instances without two disjoint QKs and **0** violations of $\mathrm{val}_{\mathrm{FSQK}} \le 1/2$ (tightest disjoint-pair count hit was `best_cnt = 1`).
- **Weighted KLS with Sources (`test_kls_and_chi.cpp`):** 2,000 random 3-colorable and 4-colorable digraphs with sources had **0** violations of $\max_{f \in \Delta(V \setminus N^+[S])} \min_Q f(Q \setminus S) \le 1/2$ (`max_lb = 0.5000`).
- **Generalized Break Digraphs $H^+$ (`test_sim_fsqk_wlqk.cpp`, `test_sa_fsqk_classes.cpp`, `test_deep_sweep.cpp`):** 1,000 random Generalized Break $H^+$ had 0 no-disjoint-QK instances; adversarial SA mutating from $\mathrm{Paley}_7 + S(3)$ produced **2,664** no-disjoint-QK hits with `max_lb(nodisj) = 0.4286` ($= 3/7$) and **0** violations.
- **Exact `Fraction` Primal-Dual Certificates (`verify_all.py`):**
  - $C_7(1,2)^+$: `disj = 14`, $\mathrm{val}_{\mathrm{FSQK}} = 2/7$
  - $\mathrm{Paley}_7^+$: `disj = 0`, $\mathrm{val}_{\mathrm{FSQK}} = 3/7$
  - $C_9(1,4)^+$: `disj = 21`, $\mathrm{val}_{\mathrm{FSQK}} = 1/3$
  - $C_{11}(1,3,4,5)^+$: `disj = 44`, $\mathrm{val}_{\mathrm{FSQK}} = 3/11$
  - $\mathrm{Paley}_{11}^+$: `disj = 0`, $\mathrm{val}_{\mathrm{FSQK}} = 5/11$
  - Theorem 1 verified on 25 random 4-colorable digraphs; Theorem 2 verified constructively on 30 source-free Semicomplete-plus-Sinks digraphs (including $\mathrm{Paley}_7 + 5$ sinks and no-strict-in-neighbor digon cases).
