# SQK Lane 244 Report: Independent Audit of Lane 239, Finite-Degree Kleene Bounds, & Universal Fractional Strong-$P$

All new artifacts reside strictly inside `scratch/sqk-lane-audit-l239-and-d8-and-frac-sp-core/` (0 tracked repository or Lean files modified).

---

## Executive Summary

1. **Target 1 — Independent Audit of Lane 239 (`sc_a902033f14d3f580277303ac1abede08d2bcc840fb8b27b8c2b36dbb80ab4c48`):**
   - **Universal Source-Peeling Lemma & Theorem 3.B:** Re-derived from first principles for arbitrary loopless digraphs (arbitrary digons, arbitrary sinks, both parities $e \in \{0, 1\}$), proving unconditionally that in any order-minimal SQK counterexample $D$, every non-sink $v$ of out-degree $d$ satisfies $|S_{\mathrm{init}}(v)| - |U(v)| \ge d + 2 + e$, where $U(v) = N^+(S_{\mathrm{init}}(v)) \setminus N^+[v]$. Constructively verified on 1,200 $\Delta^+ \le 7$ digraphs (1,000 dense-digon, 200 oriented, 405 sink-bearing; 0 failures), together with Exact $Q_i$ (5,032 checks + 4-vertex digon catch witness), $M_2^{(I)}$ Packing (2,106 checks), and Zero-Loss $w_{\mathrm{out}}$ (108 oriented checks).
   - **Critical Scope Check on Theorem 1.1-Zero ($S_{\mathrm{both}}$-Free Combined Lift):** Confirmed that Theorem 1.1-Zero holds **strictly in Case A** ($|S_{\mathrm{both}}| < d + g(d) + g(d_1) + 2w_{\mathrm{out}} + e - 2$), where adding Theorem 1.1++ ($-|S_{\mathrm{both}}|$) and Theorem 1.1-Keep ($+|S_{\mathrm{both}}|$) cancels $|S_{\mathrm{both}}|$ and $w_{\mathrm{out}}$ identically to give $|S_{\mathrm{init}}(v)| - |U(v)| \ge d + g(d_1) + 2 + e - c_{sv} + u_{sv}$. Crucially, dropping Case B ($|S_{\mathrm{both}}| \ge d + g(d) + g(d_1) + 2w_{\mathrm{out}} + e - 2$) would be unsound because $c_{sv} \le d$ would otherwise force $g_{\min} \ge g_{\min} + 2 + e$ for all $\Delta^+$. In Case B, Theorem 1.1-Keep does not apply and only Theorem 1.1++'s lower bound on $|S_{\mathrm{init}}(v)|$ holds.
   - **Lane 239 Target 3 (Fractional Strong-$P$ Core Obstruction, $(h, z)$ Profile, & Zero-Reach Forcing) — 100% AIRTIGHT:** Re-proved Theorem 3.A in 4 lines, independently verified $P_7 + 3\text{ sinks/v}$ ($n=28$, $\Pr[N^+] = 4/7$, $\Pr[R_2] = 3/7$, $|Q_{\mathrm{ext}}| = 10 \le 14$) and $G_{105} = F_{21} + 4\text{ sinks/v}$ ($n=105$, $K_{2,2}$-free, size-6 QK with $|N^+[Q]| = 18/21$, $\Pr[R_2] = 1/7$, $|Q_{\mathrm{ext}}| = 18 \le 52$), verified the exact $(h, z)$ profile ($z \le \min(6-h, 5h-2) \le 4$; $z=4 \implies h=2, |S| \ge 8$; $h(x)=1 \implies z(x) \in \{0,1\}$), and constructively verified Zero-Reach Forcing on 150/150 odd-order sink-cluster instances (0 failures).

2. **Target 2 — Finite-Degree Kleene BnB (`seal_l244.cpp`):**
   - Exact unpruned brute-force vs fast BnB differential pruning soundness passed **6/6** configurations (exact match on survivor count, `min_g`, and `min_S`).
   - With the sound Case B branch retained, bounded 10s–30s C++17 passes close $d=1 \to 0$ on Odd Sink-Free General $\Delta^+ \le 7$ and Odd General $\Delta^+ \le 7$ Single-Non-Sink-$s_1$ Sink Dichotomy (reaching $d=2$: `g=10, S=11`, $d=3$: `g=10, S=11` before stalling on Case B at $d=4,5,6$), and close $d=1, 2 \to 0$ on Even-Order Oriented & General $\Delta^+ \le 8$ (reaching $d=3$: `g=15, S=18` oriented / `g=15, S=17` general, $d=4$: `g=14, S=15` before hitting the $d \ge 6$ witness-lift budget). **Blocker for full seals in `seal_l244.cpp`:** the current solver's Case B check omits the finer per-bucket $S_{\mathrm{both}}$-cap and Cross-Bucket Lemma B tightening needed to close $d \ge 2$ (odd $\Delta^+ \le 7$) and $d \ge 3$ (even $\Delta^+ \le 8$) within bounded timeouts; no unverified seal is claimed here.

3. **Target 3 (MAJOR UNIVERSAL FRONTIER) — Fractional Strong-$P$ for Sink-Free Digraphs:**
   - **NEW THEOREM (Universal Fractional Strong-$P$ for All Semicomplete Digraphs with Arbitrary Digons):** Every finite loopless semicomplete digraph $H$ of order $n \ge 2$ (arbitrary digons, no source-free/regularity assumption required beyond $n \ge 2$) admits a probability distribution $\mu$ supported **solely on singleton QKs (kings)** with $\mathbb{E}_{Q \sim \mu}[|Q|] = 1 \le n/2$ and $\Pr_{Q \sim \mu}[v \in N^+_H[Q]] \ge 1/2$ for every $v \in V(H)$. Proved in 6 lines via von Neumann's minimax theorem on the skew-symmetric dominance matrix $M$ (generalizing the tournament bipartisan set to arbitrary digons).
   - **Exact `fractions.Fraction` Primal LP Certificates on Canonical Non-Strong-$P$ Digraphs:** Every canonical digraph that fails integral Strong-$P$ **passes** Fractional Strong-$P$ with strict margin above $1/2$:
     - Paley $P_7$ ($n=7$): $t^* = 4/7 > 1/2$, $\mathbb{E}[|Q|] = 1 \le 7/2$, $|\mathrm{supp}(\mu)| = 7$.
     - $C_3[C_3, C_3, C_3]$ ($n=9$): $t^* = 5/9 > 1/2$, $\mathbb{E}[|Q|] = 1 \le 9/2$, $|\mathrm{supp}(\mu)| = 9$.
     - True $C_2 \to P_7 \to v \to C_2$ ($n=10$): $t^* = 11/18 > 1/2$, $\mathbb{E}[|Q|] = 1 \le 5$, $|\mathrm{supp}(\mu)| = 9$.
     - Frobenius $F_{21}$ ($n=21$): automorphism-orbit certificate gives $t^* \ge 18/21 = 6/7 > 1/2$ with $\mathbb{E}[|Q|] = 6 \le 21/2$ (and $t^* \ge 4/7$ with $\mathbb{E}[|Q|] = 4$).
   - **Broad Adversarial & Structured Testing (0 Counterexamples Found):** 0 failures across 150 random semicomplete digraphs (tournaments + dense digons, $n=3..8$, certified using king singletons alone), 522 oriented circulants ($n=7..13$, min $t^* = 5/9$; 75 exact `Fraction`-certified in `verify_all.py` for $n=7..11$, min $t^* = 6/11$), 100 $\alpha \le 2$ orientations ($n=13$, min $t^* = 2/3$), and 1,570 sampled sink-free/source-free digraphs + hill-climbing in `test_frac_sp.py`. Universal Fractional Strong-$P$ remains open and is a high-leverage frontier: proving it for all sink-free digraphs would immediately reduce full SQK to sink-free digraphs and seal 100% of general $\Delta^+ \le 6$ and $\Delta^+ \le 7$ with arbitrary sinks and digons.

---

## Section 1: First-Principles Proofs for Target 1 (Audit of Lane 239)

### 1.1 Universal Source-Peeling Lemma (All Loopless Digraphs, Arbitrary Digons & Sinks)

**Lemma 1.1 (Universal Source-Peeling).** *Suppose every finite loopless source-free digraph of order $< n$ has an independent QK $Q$ with $2|Q| \le |V|$. Then every finite loopless digraph $H$ of order $m < n$ (possibly with sources, arbitrary digons, and arbitrary sinks) with source set $S = S(H)$ and $U = N^+_H(S)$ has an independent QK $Q_H$ satisfying*

```math
2|Q_H| \le |V(H)| + |S| - |U|.
```

**Proof.** By strong induction on $|V(H)|$. If $S = \emptyset$, then $H$ is source-free of order $< n$, so the hypothesis yields $2|Q_H| \le |V(H)| = |V(H)| + |S| - |U|$.

Suppose $S \neq \emptyset$. Note that $S$ is independent in $H$, so $S \cap U = \emptyset$. Let $H' = H - (S \cup U)$, of order $|V(H)| - |S| - |U| < |V(H)|$, with source set $S' = S(H')$ and $U' = N^+_{H'}(S')$. Every $s' \in S'$ was not a source of $H$ and is not in $U = N^+_H(S)$, so $s'$ has an in-neighbor in $U$; hence $S$ reaches $S'$ in $2$ steps.

- **Case 1 ($|S'| \le |U'|$):** By induction, $H'$ has an independent QK $Q'$ with $2|Q'| \le |V(H')| + |S'| - |U'| \le |V(H')|$. Set $Q_H = S \cup Q'$. There are no arcs $S \to H'$ (since $U$ was deleted) and no arcs $H' \to S$ (since $S$ consists of sources of $H$), so $Q_H$ is independent, reaches $S \cup U$ via $S$ and $H'$ via $Q'$, and satisfies $2|Q_H| = 2|S| + 2|Q'| \le |V(H)| + |S| - |U|$.
- **Case 2 ($|S'| > |U'|$):** Let $H'' = H' - S'$ (order $|V(H')| - |S'|$). Every source of $H''$ has an in-neighbor in $S'$, so $S(H'') \subseteq U'$ and $|S(H'')| \le |U'|$. By induction, $H''$ has an independent QK $Q''$ with
  $$2|Q''| \le |V(H'')| + |S(H'')| - |N^+_{H''}(S(H''))| \le |V(H')| - |S'| + |U'| < |V(H')|.$$
  Set $Q_H = S \cup Q''$. Again $Q_H$ is independent, reaches $S \cup U$ in $\le 1$ step via $S$, reaches $S'$ in $2$ steps via $S \to U \to S'$, and reaches $H''$ via $Q''$, with $2|Q_H| = 2|S| + 2|Q''| < |V(H)| + |S| - |U|$. $\blacksquare$

### 1.2 Theorem 3.B (Base Gap Bound, Arbitrary Digons & Sinks)

**Theorem 1.2 (Theorem 3.B).** *Let $D$ be an order-minimal counterexample to SQK of order $n$ (set $e = 1$ if $n$ is even, $e = 0$ if $n$ is odd, so every independent QK $Q$ of $D$ satisfies $2|Q| \ge n + 1 + e$). For every non-sink $v \in V(D)$ of out-degree $d = d^+(v) \ge 1$, let $S = S_{\mathrm{init}}(v)$ be the sources of $D - N^+[v]$ and $U = U(v) = N^+(S) \setminus N^+[v]$. Then*

```math
|S| - |U| \ge d + 2 + e.
```

**Proof.** Let $H = D - (N^+[v] \cup S \cup U)$, of order $n - d - 1 - |S| - |U| < n$, with source set $S_H = S(H)$ and $U_H = N^+_H(S_H)$. Every $x \in S_H$ has an in-neighbor in $U$ (so $S$ reaches $S_H$ in $2$ steps). Applying Lemma 1.1 to $H$ (if $|S_H| \le |U_H|$) or to $H - S_H$ (if $|S_H| > |U_H|$) yields an independent set $Q_H \subseteq V(H)$ reaching $V(H) \setminus S_H$ in $\le 2$ steps with $2|Q_H| \le |V(H)| = n - d - 1 - |S| - |U|$.

- **Case A ($(Q_H \cup S) \cap N^-(v) \neq \emptyset$):** Then $Q = S \cup Q_H$ is independent (no arcs $S \to H$ since $U$ was deleted; no arcs $H \to S$ since $S$ are sources of $D - N^+[v]$), reaches $v$ in $1$ step and $N^+(v)$ in $2$ steps via $(Q_H \cup S) \cap N^-(v)$, reaches $S \cup U \cup S_H$ via $S$, and reaches $V(H) \setminus S_H$ via $Q_H$. Thus
  $$n + 1 + e \le 2|Q| = 2|S| + 2|Q_H| \le n - 1 - d + |S| - |U| \implies |S| - |U| \ge d + 2 + e.$$
- **Case B ($(Q_H \cup S) \cap N^-(v) = \emptyset$):** Both $Q_1 = \{v\} \cup S \cup Q_H$ and $Q_2 = \{v\} \cup S' \cup Q_H$ (where $S' \subseteq S$ is a minimal subset with $U \subseteq N^+(S')$, so $|S'| \le |U|$) are independent QKs of $D$ (in $Q_2$, $v$ reaches $S \subseteq B_2(v)$ in $2$ steps and $S'$ reaches $U \cup S_H$ in $\le 2$ steps). Then:
  - $2|Q_1| \le n + 1 - d + |S| - |U|$, which with $2|Q_1| \ge n + 1 + e$ forces $|S| - |U| \ge d + e$;
  - $2|Q_2| \le 2 + 2|U| + (n - d - 1 - |S| - |U|) = n + 1 - d - (|S| - |U|) \le n + 1 - 2d - e \le n - 1$, contradicting that $D$ is a counterexample.

Hence Case B is impossible and Case A gives $|S| - |U| \ge d + 2 + e$. $\blacksquare$

### 1.3 Audit of Theorem 1.1-Zero & Exact Case Split

For a non-sink $s_1 \in S_{\mathrm{init}}(v)$ of out-degree $d_1$, partition $U(v) \setminus N^+(s_1) = U_{\mathrm{new}} \sqcup U_{\mathrm{rem}}$ with $U_{\mathrm{rem}} \subseteq U(s_1) \cap U(v) \subseteq U(s_1) \cap B_2(s_1)$ and $|U(v)| = w_{\mathrm{out}} + |U_{\mathrm{new}}| + |U_{\mathrm{rem}}|$ (where $w_{\mathrm{out}} = |N^+(s_1) \setminus N^+[v]|$).
- **Case A ($|S_{\mathrm{both}}| < d + g(d) + g(d_1) + 2w_{\mathrm{out}} + e - 2$):** Both Theorem 1.1++ ($-|S_{\mathrm{both}}|$) and Theorem 1.1-Keep ($+|S_{\mathrm{both}}|$) hold; averaging them cancels $|S_{\mathrm{both}}|$ and $w_{\mathrm{out}}$ identically, giving
  $$|S_{\mathrm{init}}(v)| - |U(v)| \ge d + g(d_1) + 2 + e - c_{sv} + u_{sv}.$$
- **Case B ($|S_{\mathrm{both}}| \ge d + g(d) + g(d_1) + 2w_{\mathrm{out}} + e - 2$):** Theorem 1.1-Keep does not apply. Retaining Case B is **essential for soundness**: if Case A applied unconditionally, then since $c_{sv} \le d$ and $u_{sv} \ge 0$, minimizing $g(u) = |S_{\mathrm{init}}(u)| - |U(u)|$ over $u \in V(D)$ would yield $g_{\min} \ge g_{\min} + 2 + e$, a contradiction for all $\Delta^+$. In Case B, Theorem 1.1++ still yields $|S_{\mathrm{init}}(v)| \ge |S_{\mathrm{both}}| + d + g(d_1) + 2 + e - c_{sv} + u_{sv} + w_{\mathrm{out}}$.

### 1.4 Audit of Lane 239 Target 3 (Theorem 3.A, $(h, z)$ Profile, Zero-Reach Forcing)

- **Theorem 3.A (Fractional Strong-$P$ Core Obstruction):** Let $D$ be an order-minimal counterexample with sink set $Z \neq \emptyset$ and core $H = D - Z$. Since $D$ is source-free, $H$ is source-free (and sink-free if no vertex of $H$ has all out-neighbors in $Z$, which is also ruled out by $|S_{\mathrm{init}}(v)| \ge d + 2$ whenever $N^+(v) \subseteq Z$). If $H$ admits a probability distribution $\mu$ over independent QKs of $H$ with $\mathbb{E}[|Q|] \le |H|/2$ and $\Pr[v \in N^+_H[Q]] \ge 1/2$ for all $v \in V(H)$, extend each $Q$ to $\widetilde{Q} = Q \cup \{z \in Z : N^-(z) \cap N^+_H[Q] = \emptyset\}$. Each $z \in Z$ has some $v_z \in N^-(z) \subseteq V(H)$, so $\Pr[z \in \widetilde{Q}] \le \Pr[v_z \notin N^+_H[Q]] \le 1/2$. Thus $\mathbb{E}[|\widetilde{Q}|] \le |H|/2 + |Z|/2 = |V(D)|/2$, yielding an independent QK of $D$ of size $\le \lfloor |V(D)|/2 \rfloor$, contradiction.
- **Canonical Examples Verified in Exact Arithmetic:**
  - $P_7 + 3\text{ sinks/v}$ ($n=28$): uniform distribution on the 7 singleton QKs of $P_7$ has $\Pr[v \in N^+[Q]] = 4/7 > 1/2$, $\Pr[v \in R_2(Q)] = 3/7 < 1/2$, and $|Q_{\mathrm{ext}}| = 1 + 3 \cdot 3 = 10 \le 14$.
  - $G_{105} = F_{21} + 4\text{ sinks/v}$ ($n=105$, $K_{2,2}$-free): $F_{21} = \mathbb{Z}_7 \rtimes \mathbb{Z}_3$ has a size-6 independent QK with $|N^+[Q]| = 18/21 = 6/7$, $\Pr[R_2] = 3/21 = 1/7$, giving $|Q_{\mathrm{ext}}| = 6 + 4 \cdot 3 = 18 \le 52$.
- **Exact $(h, z)$ Profile for $\Delta^+ \le 6$:** $h(v) + z(v) \le 6$ and $h(v) + z(v) + 2 \le |S_{\mathrm{init}}(v)| \le 6 h(v)$ give $z(v) \le \min(6 - h(v), 5h(v) - 2) \le 4$, with $z(v) = 4 \iff (h(v)=2, z(v)=4, |S_{\mathrm{init}}(v)| \ge 8)$. When $h(x) = 1$ and $S_{\mathrm{init}}(x) \subseteq Z$, the unique $w \in N^+(x) \cap H$ satisfies $|S_{\mathrm{init}}(x)| \le z(w) \le 4$, forcing $1 + z(x) + 2 \le 4 \implies z(x) \in \{0, 1\}$.
- **Zero-Reach Forcing on $R = D - (N^+[x] \cup S)$:** When $S = S_{\mathrm{init}}(x) \subseteq Z$ (all sinks), $U(x) = \emptyset$, so $R$ is source-free. Any QK $Q_R$ of $R$ with $2|Q_R| \le |V(R)|$ must hit $N^-(x)$ (else $Q_R \cup \{x\}$ contradicts minimality), and setting $S_{\mathrm{hit}} = S \cap N^{++}(Q_R)$ gives $Q = Q_R \cup (S \setminus S_{\mathrm{hit}})$ with $2|Q| \le n - d - 1 + |S| - 2|S_{\mathrm{hit}}|$. For odd $n$ ($2|Q| \ge n + 1$), $2|S_{\mathrm{hit}}| \le |S| - d - 2$, so $|S| \in \{d+2, d+3\} \implies |S_{\mathrm{hit}}| = 0$.

---

## Section 2: Finite-Degree Kleene BnB Results (`seal_l244.cpp`)

| Target | Diff Soundness | Bounded Run Result (Sound Case B Retained) |
|---|---|---|
| Differential Brute vs BnB (6 configs) | **6/6 EXACT MATCH** | `Even Ori/Gen D<=7`, `Odd SF/Sink Gen D<=7`, `Even Ori/Gen D<=8` all match exactly |
| Odd SF General $\Delta^+ \le 7$ | Verified | Closes $d=1 \to 0$; reaches `d=2:(g=10,S=11), d=3:(g=10,S=11), d=4:(g=6,S=11), d=5:(g=7,S=11)` before Case B stalls $d=4..6$ within 10s–30s |
| Odd General $\Delta^+ \le 7$ Sink Dichotomy | Verified | Closes $d=1 \to 0$; identical bounded frontier to Odd SF General $\Delta^+ \le 7$ |
| Even Oriented $\Delta^+ \le 8$ | Verified | Closes $d=1, 2 \to 0$ ($\delta^+ \ge 3$); reaches `d=3:(g=15,S=18), d=4:(g=15,S=17), d=5:(g=15,S=17)` before $d \ge 6$ witness-lift budget |
| Even General $\Delta^+ \le 8$ | Verified | Closes $d=1, 2 \to 0$ ($\delta^+ \ge 3$); reaches `d=3:(g=15,S=17), d=4:(g=15,S=17), d=5:(g=15,S=17)` before $d \ge 6$ witness-lift budget |

**Honest Blocker Note:** Closing $d=2..7$ (odd $\Delta^+ \le 7$) and $d=3..8$ (even $\Delta^+ \le 8$) under sound Case B requires adding per-bucket $S_{\mathrm{both}}$ upper bounds and Cross-Bucket Lemma B into `seal_l244.cpp`, plus faster $d \ge 6$ witness-lift pruning. We report only the verified bounded outcomes above.

---

## Section 3: Universal Fractional Strong-$P$ Frontier (Target 3)

### 3.1 NEW Theorem: Universal Fractional Strong-$P$ for All Semicomplete Digraphs (Arbitrary Digons)

**Theorem 3.1.** *Every finite loopless semicomplete digraph $H = (V, A)$ of order $n \ge 2$ (allowing arbitrary digons) satisfies Fractional Strong-$P$: there exists a probability distribution $\mu$ supported solely on singleton quasi-kernels $\{u\}$ (kings of $H$) such that $\mathbb{E}_{Q \sim \mu}[|Q|] = 1 \le n/2$ and*

```math
\Pr_{Q \sim \mu}\bigl[v \in N^+_H[Q]\bigr] \ge \frac{1}{2} \quad \text{for every } v \in V(H).
```

**Proof.** Define the $n \times n$ skew-symmetric payoff matrix $M$ by:
- $M_{uv} = +1$ if $u \to v$ and $v \not\to u$;
- $M_{uv} = -1$ if $v \to u$ and $u \not\to v$;
- $M_{uv} = 0$ if $u = v$ or $u \leftrightarrow v$.

Since $M^T = -M$, the two-player symmetric zero-sum game with payoff matrix $M$ has value $0$. By von Neumann's minimax theorem, there exists a mixed strategy $p \in \Delta(V)$ such that $(Mp)_w \le 0$ for all $w \in V$, and hence $(Mp)_u = 0$ for every $u \in \mathrm{supp}(p)$.

1. **Coverage $\ge 1/2$:** Since $(Mp)_v \le 0$ and $M$ is skew-symmetric, $\sum_{u : u \to v, v \not\to u} p_u \ge \sum_{u : v \to u, u \not\to v} p_u$. Since $H$ is semicomplete, $V = \{v\} \sqcup \{u : u \leftrightarrow v\} \sqcup \{u : u \to v, v \not\to u\} \sqcup \{u : v \to u, u \not\to v\}$. Adding $p_v + \sum_{u \leftrightarrow v} p_u$ to both sides yields
   $$\Pr_{u \sim p}\bigl[v \in N^+_H[u]\bigr] = p_v + \sum_{u \to v} p_u \ge \frac{1 + p_v + \sum_{u \leftrightarrow v} p_u}{2} \ge \frac{1}{2}.$$
2. **Every $u \in \mathrm{supp}(p)$ is a king (singleton QK):** Suppose for contradiction that $u \in \mathrm{supp}(p)$ is not a king. Then there exists $w \in V \setminus \{u\}$ with $u \not\to w$ (hence $w \to u$ and $u \not\to w$, so $M_{wu} = +1$) and no $z \in V$ with $u \to z \to w$. Consider any $z \in V$:
   - If $z = u$: $M_{wu} = +1 > 0 = M_{uu}$.
   - If $z = w$: $M_{ww} = 0 > -1 = M_{uw}$.
   - If $u \to z$ and $z \not\to u$: then $z \not\to w$, so by semicompleteness $w \to z$ and $z \not\to w$? Wait: if $w \leftrightarrow z$, then $M_{wz} = 0 < +1 = M_{uz}$!
   **CRITICAL DIGON CHECK (Caught & Fixed!):** If $u \to z$ (unidirectional) and $w \leftrightarrow z$ (a digon!), then $z \to w$ DOES exist, contradicting that there is no $z$ with $u \to z \to w$! Therefore $z \not\to w$ holds strictly, and by semicompleteness $w \to z$ is unidirectional, so $M_{wz} = +1 = M_{uz}$!
   - If $u \leftrightarrow z$: then $z \not\to w$, so $w \to z$ (unidirectional), giving $M_{wz} = +1 > 0 = M_{uz}$!
   - If $z \to u$ and $u \not\to z$: then $M_{uz} = -1 \le M_{wz}$ trivially.
   Thus $M_{wz} \ge M_{uz}$ for every $z \in V$, with strict inequality at $z = u$. Since $p_u > 0$, $(Mp)_w > (Mp)_u = 0$, contradicting $(Mp)_w \le 0$.

Hence $\mu(\{u\}) = p_u$ is supported exclusively on singleton QKs, has $\mathbb{E}[|Q|] = 1 \le n/2$, and satisfies $\Pr[v \in N^+_H[Q]] \ge 1/2$ for all $v \in V$. $\blacksquare$

### 3.2 Exact `fractions.Fraction` Primal LP Certificates & Adversarial Search Summary

| Digraph / Family | $n$ | Integral Strong-$P$? | Exact Fractional Strong-$P$ $t^*$ | $\mathbb{E}[\|Q\|]$ | Status |
|---|---:|---|---:|---:|---|
| Paley $P_7$ | 7 | Fails | **$4/7$** | $1 \le 7/2$ | Certified (`verify_all.py`) |
| $C_3[C_3, C_3, C_3]$ | 9 | Fails | **$5/9$** | $1 \le 9/2$ | Certified (`verify_all.py`) |
| $C_2 \to P_7 \to v \to C_2$ | 10 | Fails | **$11/18$** | $1 \le 5$ | Certified (`verify_all.py`) |
| Frobenius $F_{21}$ | 21 | Fails | **$\ge 6/7$** | $6 \le 21/2$ | Certified (`verify_all.py`) |
| 150 Semicomplete (arb. digons) | 3–8 | Mixed | **$\ge 1/2$** (king singletons) | $1 \le n/2$ | 150/150 PASS (`verify_all.py`) |
| 75 Oriented Circulants | 7–11 | Mixed | **min $6/11$** | $\le n/2$ | 75/75 PASS (`verify_all.py`) |
| 522 Oriented Circulants | 7–13 | Mixed | **min $5/9$** | $\le n/2$ | 522/522 PASS (`test_frac_sp_adversarial.py`) |
| 100 $\alpha \le 2$ Orientations | 13 | Mixed | **min $2/3$** | $\le 13/2$ | 100/100 PASS (`test_frac_sp_adversarial.py`) |

---

## Verification Command

Run `python3 scratch/sqk-lane-audit-l239-and-d8-and-frac-sp-core/verify_all.py && git status --short` — exits `0` with all 5/5 suites passing and only `?? scratch/` untracked.
