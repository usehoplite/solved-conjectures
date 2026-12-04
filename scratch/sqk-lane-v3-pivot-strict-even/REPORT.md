# SQK Lane Report: `v3` Cluster-QK `Hd3` Pivoting Refutation & Unconditional Out-Kernel Strict Even-Order SQK

All claims, counterexamples, and constructive proof algorithms below are independently verified with exact integer arithmetic in `scratch/sqk-lane-v3-pivot-strict-even/verify_all.py` (all 3 suites pass, exit 0). No tracked repository or Lean files were modified.

---

## Executive Summary

1. **Target 1 (`v3` `N^-(A) \ A` Cluster-QK `Hd3` Pivoting) — SHARPLY REFUTED across ALL 4 repair modes:**
   - **Standard `v3` (`U1`-lift on `V \ N^+[I]`)** obeys Lane 64 Theorem 1.3 (no 1-cycles/fixed points), **but enters deterministic 2-cycles** on:
     - **11-vertex oriented source-free digraph** `G11_V3_Ori` (`[0,0,576,0,0,1408,32,518,0,9,528]`, `Q0 = 63 = {0,1,2,3,4,5} <-> Q1 = 1481 = {0,3,6,7,8,10}` under `mode=0` `U1-keep`, while `{2, 5}` is a size-2 QK passing `Hd3`),
     - **10-vertex general source-free digraphs** `G10_V3_U1` (`[32,24,0,262,8,512,0,97,0,128]`, `mode=0`, 2-cycle from `Q0=583`) and `G10_V3_U1only` (`[0,4,306,0,0,0,0,512,72,129]`, `mode=2`, 2-cycle from `Q0=203`).
     - Across 11,150 bad-`Hd3` QKs on random $n = 10..16$ source-free digraphs: **34 deterministic cycles** in `mode=0` (`U1-keep`) and **51 deterministic cycles** in `mode=2` (`U1-only`), plus nondeterministic 2/3/6-cycles under arbitrary `Q_rep` / `Q_U` choices.
   - **Iterated `U2`-repair (`V \ N^{\le 2}[I]`)** breaks Lane 64 Theorem 1.3 (fixed-point freedom) and enters **deterministic 1-cycles (fixed points)** even on:
     - **11-vertex strongly connected, sink-free digraph** `G11_V3_SC_U2` (`[676,1,384,2,32,72,6,1040,2,1,4]`, `Q0 = 1880 = {3,4,6,8,9,10}`, 1-cycle in both `mode=1` `U2-keep` and `mode=3` `U2-only`), because a later `U2`-repair step can delete `Q_rep` and re-insert `A`,
     - **12-vertex oriented source-free digraph** `G12_V3_Ori_U2` (`[2048,0,66,0,0,0,0,9,1200,4,640,256]`, `Q0 = 1147`, 1-cycle in `mode=1`).
   - **New Unconditional `Hd3_any` Classes (Theorem 1.2):** `Hd3_any` remains **unrefuted (0 CEs)** and holds unconditionally (incl. digons) for all source-free digraphs with $\gamma_{QK}(D) \le 2$ (including all semicomplete digraphs), all semicomplete $k$-partite digraphs ($k \ge 2$, diameter $\le 2$ + Heard–Huang 2008), and all local-in-king-covered / unblocked digraphs of component undirected diameter $\le 3$.

2. **Target 2A (Out-Kernel Strict Even-Order SQK) — PROVED UNCONDITIONALLY (incl. Digons):**
   - **Theorem 2.1:** Every finite loopless source-free digraph $D$ of even order $n = 2k$ ($k \ge 1$) possessing an out-kernel $K$ satisfies $\gamma_{QK}(D) \le k - 1$ unless $D$ is a disjoint union of even directed cycles (including digons $C_2$).
   - **Proof method:** Out-Kernel Pruning reduces to $|K| = |B| = k$ with $N^+_D(x_i) = \{b_i\}$ a perfect matching (so $|Q| \le k$ for every independent set $Q$). If $D[B]$ is edgeless, $B$ is also an out-kernel and $D$ is a union of even cycles. If $D[B]$ has an arc $b_u \to b_v$, the 5-line **Active-Vertex Pruning Lemma** shows any QK containing $b_u$ prunes to size $\le k - 1$, and an inclusion-minimal CL-lift from $D - N^+_D[b_1]$ (and $D - (N^+_D[b_1] \cup \{x_1\})$ when $x_1$ is 2-dominated by $b_1$) always produces an active-vertex QK or a QK of size $\le k - 1$.
   - Verified constructively on 2,000 reduced instances ($k = 2..8$, $n = 4..16$, incl. digons) with 0 failures and on 31,500 random reduced instances in C++17 (`probe_ok_even_and_mg.cpp`, `test_ok_rules.cpp`).

3. **Target 2B ($M + \gamma - m$ Threshold Hierarchy for V1D-SQK CEs):**
   - **Exact closed form** for all $T_{2m+1}$-core V1D-SQK counterexamples ($k = 2m+1, r = (m+1)s$): $M + \gamma - m = -k - (m+1)s \le -11$, maximized at `D_sink(8, 4)` ($m=25, M=13, \gamma=1, M+\gamma-m=-11$).
   - **Disjoint-Union Invariance / Monotonicity (Proposition 2.2):** For any source-free $C$ satisfying SQK ($\gamma_{QK}(C) \le |V(C)|/2$), $H \mapsto H \sqcup C$ changes $M + \gamma - m$ by $2\gamma_{QK}(C) - |V(C)| \le 0$ (equality for $C = C_2$), so disjoint padding can never push $M + \gamma - m$ toward $-1$.
   - Multi-hub constructions (`MultiHub(k, r, s)`) and seeded SA (oriented and with digons, $m = 10..34$) never exceeded $M + \gamma - m = -11$ on any V1D-SQK counterexample ($M > \lfloor m/2 \rfloor$), leaving a wide gap of $10$ below Theorem 2.4's Tight `H2_allmin` threshold ($-1$).

---

## Theorem 2.1 — Complete Proof of Out-Kernel Strict Even-Order SQK (incl. Digons)

**Theorem 2.1.** Let $D = (V, A)$ be a finite loopless source-free digraph of even order $n = 2k$ ($k \ge 1$) with an out-kernel $K$ ($K$ independent and $V = K \cup N^+_D(K)$). If $\gamma_{QK}(D) \ge k$, then $D$ is a disjoint union of even directed cycles (where a digon $C_2$ is a 2-cycle).

**Proof.** Let $B = V \setminus K = N^+_D(K)$.

1. **Reduction to a $K \to B$ perfect matching.** Since $K \in \mathcal{Q}(D)$, we have $k \le \gamma_{QK}(D) \le |K|$. Let $Q^* \subseteq K$ be inclusion-minimal such that $N^+_D(Q^*) = B$. Every $v \in K \setminus Q^*$ is not a source and $K$ is independent, so $N^-_D(v) \subseteq B = N^+_D(Q^*)$, making $Q^*$ a quasi-kernel of $D$. By minimality of $Q^*$, each $x \in Q^*$ has a private out-neighbor $p(x) \in B$ with $N^-_D(p(x)) \cap Q^* = \{x\}$, so $k \le \gamma_{QK}(D) \le |Q^*| \le |B| = 2k - |K|$. Hence $|Q^*| = |K| = |B| = k$, $Q^* = K$, and $p: K \to B$ is a bijection. Relabeling $K = \{x_1, \dots, x_k\}$ and $B = \{b_1, \dots, b_k\}$ with $b_i = p(x_i)$, we have $N^+_D(x_i) = \{b_i\}$ for every $i \in \{1, \dots, k\}$. Because $x_i \to b_i$ is an arc for every $i$, every independent set $Q \subseteq V$ satisfies $|Q \cap \{x_i, b_i\}| \le 1$ for all $i$, and therefore $|Q| \le k$ with equality iff $|Q \cap \{x_i, b_i\}| = 1$ for all $i$.

2. **Case 1: $D[B]$ has no arcs.** Then $B$ is independent; since $D$ is source-free and $K$ is independent, every $x_i \in K$ has an in-neighbor in $B$, so $B$ is also an out-kernel of $D$. Applying Step 1 to $B$, the arcs from $B$ to $K$ also form a perfect matching. Thus $d^+_D(v) = d^-_D(v) = 1$ for all $v \in V$, and $D$ is a disjoint union of directed cycles alternating between $K$ and $B$ (all of even length $\ge 2$).

3. **Case 2: $D[B]$ has at least one arc.** We prove $\gamma_{QK}(D) \le k - 1$ (contradiction).

   **Claim A (Active-Vertex Pruning).** If $Q \in \mathcal{Q}(D)$ contains some $b_u \in B$ with an out-neighbor $b_v \in B$ ($u \neq v$), then $\gamma_{QK}(D) \le k - 1$.

   *Proof of Claim A.* Assume $|Q| = k$ (else done), so $|Q \cap \{x_i, b_i\}| = 1$ for all $i$. Since $b_u \in Q$ and $b_u \to b_v$, we have $b_v \notin Q$ and thus $x_v \in Q$. Let $Q' = Q \setminus \{x_v\}$ (independent, size $k - 1$). Every $w \in V \setminus \{x_v\}$ that was 2-dominated by $x_v$ lies in $\{b_v\} \cup N^+_D(b_v)$ (since $N^+_D(x_v) = \{b_v\}$), so $w$ is 1- or 2-dominated by $b_u \in Q'$ via $b_u \to b_v$. Finally, $x_v$ has an in-neighbor $b_j \in B$: if $j = v$, then $b_u \to b_v \to x_v$ 2-dominates $x_v$ from $Q'$; if $j \neq v$, then $|Q \cap \{x_j, b_j\}| = 1$ gives either $b_j \in Q'$ ($b_j \to x_v$) or $x_j \in Q'$ ($x_j \to b_j \to x_v$). Hence $Q' \in \mathcal{Q}(D)$ of size $k - 1$. $\square$

   Now fix any arc $b_1 \to b_2$ in $D[B]$, set $D_1 = D - N^+_D[b_1]$, and let $Q_1$ be an **inclusion-minimal** quasi-kernel of $D_1$. By the Chvátal–Lovász lift, $Q = Q_1 \cup (\{b_1\} \setminus N^+_D(Q_1)) \in \mathcal{Q}(D)$.
   - If $|Q| \le k - 1$, done.
   - If $b_1 \in Q$, Claim A (using $b_1 \to b_2$) gives $\gamma_{QK}(D) \le k - 1$.
   - If $b_1 \notin Q$ and some $b_r \in Q_1 \cap B$ has $b_r \to b_1$, Claim A (using $b_r \to b_1$) gives $\gamma_{QK}(D) \le k - 1$.
   - Otherwise $|Q| = k$, $Q = Q_1$, and no $b_r \in Q_1 \cap B$ has an arc to $b_1$. Since $b_1 \in N^+_D(Q_1)$ and $N^-_D(b_1) \cap K = \{x_1\}$, we must have $x_1 \in Q_1 \subseteq V(D_1)$ (so $b_1 \not\to x_1$). Since $D$ is source-free, $x_1$ has an in-neighbor $b_j \in B \setminus \{b_1\}$.
     - **Subcase (i): $b_j \in V(D_1)$.** Since $|Q_1| = k$, $|Q_1 \cap \{x_j, b_j\}| = 1$. As $b_j \to x_1 \in Q_1$, we have $b_j \notin Q_1$, so $x_j \in Q_1 \setminus \{x_1\}$ and $x_j \to b_j \to x_1$ lies inside $D_1$. Since $N^+_D(x_1) = \{b_1\} \notin V(D_1)$, $Q_1 \setminus \{x_1\}$ is still a quasi-kernel of $D_1$, contradicting the inclusion-minimality of $Q_1$.
     - **Subcase (ii): $b_j \notin V(D_1)$.** Then $b_1 \to b_j \to x_1$ 2-dominates $x_1$ in $D$. Let $D_2 = D - (N^+_D[b_1] \cup \{x_1\})$ and let $Q_2$ be any quasi-kernel of $D_2$.
       - If $b_1 \notin N^+_D(Q_2)$, then $Q^* = Q_2 \cup \{b_1\} \in \mathcal{Q}(D)$ (since $b_1$ 0/1-dominates $N^+_D[b_1]$ and 2-dominates $x_1$ via $b_1 \to b_j \to x_1$), and Claim A on $b_1 \to b_2$ gives $\gamma_{QK}(D) \le k - 1$.
       - If $b_1 \in N^+_D(Q_2)$, then since $x_1 \notin V(D_2)$, some $b_r \in Q_2 \cap B$ has $b_r \to b_1$. If $Q_2$ 2-dominates $x_1$, then $Q_2 \in \mathcal{Q}(D)$; otherwise $Q_2$ has no arc to $x_1$ and $N^+_D(x_1) = \{b_1\} \notin V(D_2)$, so $Q_2 \cup \{x_1\} \in \mathcal{Q}(D)$. In either case the resulting QK contains $b_r$ with $b_r \to b_1$, so Claim A gives $\gamma_{QK}(D) \le k - 1$. $\blacksquare$

---

## Files Produced

- `scratch/sqk-lane-v3-pivot-strict-even/verify_all.py`: Exact integer verification of all 5 `v3` cycle witnesses, the constructive Theorem 2.1 algorithm on 2,000 reduced digraphs, and exact $M + \gamma - m$ values.
- `scratch/sqk-lane-v3-pivot-strict-even/attack_v3_cycles.cpp`: Phase 1 nondeterministic & deterministic `v3` cycle hunter + Phase 2 SA.
- `scratch/sqk-lane-v3-pivot-strict-even/attack_v3_u2_and_sc.cpp`: All 4 `v3` repair modes (`U1-keep`, `U2-keep`, `U1-only`, `U2-only`) across general, sink-free, and strongly connected digraphs.
- `scratch/sqk-lane-v3-pivot-strict-even/attack_v3_sc_minqk.cpp`: SC oriented & min-QK `v3` cycle sweep.
- `scratch/sqk-lane-v3-pivot-strict-even/probe_ok_even_and_mg.cpp`, `test_ok_rules.cpp`, `attack_mg_seeded.cpp`, `attack_mg_sharp.cpp`, `probe_v3_gadgets_and_mg.cpp`: Out-Kernel Strict Even-Order census/rules and $M + \gamma - m$ seeded SA / structured family sweeps.
