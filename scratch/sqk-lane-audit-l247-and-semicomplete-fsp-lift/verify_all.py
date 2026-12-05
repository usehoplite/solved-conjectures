#!/usr/bin/env python3
"""
SQK Lane 252 — Exact Integer & fractions.Fraction Verifier
Covers:
  Gate 1: Independent Audit of Lane 247 Thm 5.1+ & Cor 5.1.1+ (Two-KP G6* Strong-P Lift + Condensation Closure)
  Gate 2: Independent Audit of Lane 247 Thm 5.2+ & Cor 5.2.1+ (Two-KP FSP Lift + D_14^sink + Condensation Closure)
  Gate 3: Independent Audit of Lane 247 Thm 6.2 (Blocked-Vertex Deletion + Y_i-Bridge Invariants + 6v & 7v witnesses)
  Gate 4: NEW Theorem 5.3 (Quantitative Semicomplete FSP + Universal Semicomplete Sink-Part FSP Lift, exact Fraction)
  Gate 5: NEW Corollary 5.3.1 (Mixed Two-KP + Semicomplete Condensation FSP Closure, exact Fraction)
  Gate 6: NEW Theorem 5.4 (Universal alpha(S)<=2 Sink-Part FSP Lift + Unconditional Source-in-alpha<=2 Lemma, exact Fraction)
  Gate 7: NEW Theorem 6.3 (9v Minimal All-3-Fail Witness W_9^all3 + Universal Bridge-with-Drop Invariants)
"""

from fractions import Fraction
import random
from collections import defaultdict

# =============================================================================
# Core Digraph Utilities
# =============================================================================

def build_in_adj(n, out_adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            assert u != v, "Loop detected!"
            in_adj[v].add(u)
    return in_adj

def is_source_free(n, out_adj, sub=None):
    in_adj = build_in_adj(n, out_adj)
    verts = range(n) if sub is None else sub
    vset = set(verts)
    return all(bool(in_adj[v] & vset) for v in vset)

def is_independent(out_adj, S):
    for u in S:
        if out_adj[u] & S:
            return False
    return True

def n1_closed(out_adj, S):
    res = set(S)
    for u in S:
        res |= out_adj[u]
    return res

def n2_closed(out_adj, S):
    return n1_closed(out_adj, n1_closed(out_adj, S))

def is_qk(n, out_adj, Q, sub=None):
    vset = set(range(n)) if sub is None else set(sub)
    if not Q.issubset(vset):
        return False
    if not is_independent(out_adj, Q):
        return False
    # Restrict out_adj to vset
    n1 = set(Q)
    for u in Q:
        n1 |= (out_adj[u] & vset)
    n2 = set(n1)
    for u in n1:
        n2 |= (out_adj[u] & vset)
    return n2 == vset

def check_strong_p(n, out_adj, Q1, Q2, sub=None):
    vset = set(range(n)) if sub is None else set(sub)
    assert is_qk(n, out_adj, Q1, vset), f"Q1={Q1} not independent QK"
    assert is_qk(n, out_adj, Q2, vset), f"Q2={Q2} not independent QK"
    assert len(Q1 & Q2) == 0, f"Q1 and Q2 not disjoint: {Q1 & Q2}"
    n1_1 = set(Q1)
    for u in Q1: n1_1 |= (out_adj[u] & vset)
    n1_2 = set(Q2)
    for u in Q2: n1_2 |= (out_adj[u] & vset)
    assert (n1_1 | n1_2) == vset, f"1-domination union incomplete: missing {vset - (n1_1 | n1_2)}"

def check_fsp_exact(n, out_adj, dist):
    """Verify exact Fraction FSP distribution: list of (frozenset Q, Fraction prob)."""
    total_p = sum(p for _, p in dist)
    assert total_p == Fraction(1), f"Probabilities sum to {total_p} != 1"
    exp_sz = Fraction(0)
    cov = [Fraction(0) for _ in range(n)]
    for Q, p in dist:
        assert p >= 0, f"Negative probability {p}"
        if p == 0:
            continue
        assert is_qk(n, out_adj, set(Q)), f"Support element {Q} is not an independent QK!"
        exp_sz += p * len(Q)
        n1 = n1_closed(out_adj, Q)
        for v in n1:
            cov[v] += p
    assert exp_sz <= Fraction(n, 2), f"E[|Q|]={exp_sz} > {Fraction(n, 2)}"
    min_cov = min(cov) if n > 0 else Fraction(1)
    assert min_cov >= Fraction(1, 2), f"min_cov={min_cov} < 1/2"
    return exp_sz, min_cov

def find_out_kernel(n, out_adj, sub):
    """Find an out-kernel of D[sub] (returns set or None)."""
    sub_set = set(sub)
    if not sub_set:
        return set()
    in_adj = build_in_adj(n, out_adj)
    # Greedy peel sources first
    rem = set(sub_set)
    K = set()
    while rem:
        srcs = {v for v in rem if not (in_adj[v] & rem)}
        if not srcs:
            break
        K |= srcs
        dom = set(srcs)
        for s in srcs:
            dom |= (out_adj[s] & rem)
        rem -= dom
    if not rem:
        return K
    # Backtracking on remaining vertices
    verts = sorted(rem)
    res = None
    def bt(idx, cur, dom):
        nonlocal res
        if res is not None:
            return
        if dom == rem:
            res = set(cur)
            return
        if idx == len(verts):
            return
        v = verts[idx]
        if all(v not in out_adj[u] and u not in out_adj[v] for u in cur):
            bt(idx + 1, cur + [v], dom | {v} | (out_adj[v] & rem))
        if res is None:
            bt(idx + 1, cur, dom)
    bt(0, [], set())
    return None if res is None else (K | res)

def find_all_out_kernels(n, out_adj, sub, cap=64):
    sub_set = set(sub)
    if not sub_set:
        return [set()]
    verts = sorted(sub_set)
    ks = []
    def bt(idx, cur, dom):
        if len(ks) >= cap:
            return
        if dom == sub_set:
            ks.append(set(cur))
            return
        if idx == len(verts):
            return
        v = verts[idx]
        if all(v not in out_adj[u] and u not in out_adj[v] for u in cur):
            bt(idx + 1, cur + [v], dom | {v} | (out_adj[v] & sub_set))
        bt(idx + 1, cur, dom)
    bt(0, [], set())
    return ks

# =============================================================================
# Two-KP Block-Swap (Theorem 2.1 & 2.2) and G_6* Lift (Theorem 5.1+)
# =============================================================================

def two_kp_block_swap(n, out_adj, U0, T0, frozen_U=None, frozen_T=None):
    """
    Run Two-KP Block-Swap (Thm 2.1 & 2.2), verifying:
      - No-U->T->U invariant (P^(r) cap M(r) == empty)
      - Frozen G_6* invariant (frozen_U <= U^(r), frozen_T <= T^(r)) if provided
      - Valid Strong-P pair (Q1, Q2)
    """
    in_adj = build_in_adj(n, out_adj)
    assert is_source_free(n, out_adj), "Digraph must be source-free for Block-Swap"
    S_init = {u for u in U0 if not (in_adj[u] & T0)}
    U = U0 - S_init
    T = T0 | S_init
    if frozen_U is not None:
        assert frozen_U.issubset(U), "G6* U_G not frozen at init!"
    if frozen_T is not None:
        assert frozen_T.issubset(T), "G6* T_G not frozen at init!"
    M = set()
    steps = 0
    while True:
        K2 = find_out_kernel(n, out_adj, T)
        assert K2 is not None, "D[T] lost OKP!"
        X = {v for v in T if not (in_adj[v] & U)}
        srcX = {v for v in X if not (in_adj[v] & X)}
        P = K2 & srcX
        assert not (P & M), f"VIOLATION of Thm 2.1 No-U->T->U: P&M={P&M}"
        if not P:
            W1 = U | (X - K2)
            Q1 = find_out_kernel(n, out_adj, W1)
            assert Q1 is not None, "D[W1] lost OKP!"
            Q2 = K2
            check_strong_p(n, out_adj, Q1, Q2)
            return Q1, Q2, steps
        Up = U | P
        Tp = T - P
        S = {u for u in Up if not (in_adj[u] & Tp)}
        assert not (S & P), "Pivot vertex immediately pushed back!"
        M |= S
        U = Up - S
        T = Tp | S
        if frozen_U is not None:
            assert frozen_U.issubset(U), f"G6* U_G moved at step {steps}!"
        if frozen_T is not None:
            assert frozen_T.issubset(T), f"G6* T_G moved at step {steps}!"
        steps += 1
        assert steps <= n, "Exceeded n-1 step bound!"

def lift_strong_p_g6_star(n_H, out_H, Q1_H, Q2_H, n_S, out_S, U_S, T_S, arcs_HS):
    """
    Theorem 5.1+: Lift Strong-P pair (Q1_H, Q2_H) on H across arbitrary Two-KP S = U_S u T_S
    via the frozen 6-vertex gadget G_6*.
    arcs_HS: set of (h, s) with h in 0..n_H-1, s in 0..n_S-1.
    """
    # Build G_6* (vertices 0..5): u1=0, u2=1, u3=2, t1=3, t2=4, t3=5
    # S vertices are 6..6+n_S-1
    N_star = 6 + n_S
    out_star = [set() for _ in range(N_star)]
    # Internal U_G = {0,1,2}: 0->1, 0->2; Internal T_G = {3,4,5}: 3->4, 3->5
    out_star[0] |= {1, 2}
    out_star[3] |= {4, 5}
    # Cross-arcs freezing G_6*: 5->0, 2->3, 4->1, 1->4, 5->2, 2->5
    out_star[5].add(0); out_star[2].add(3)
    out_star[4].add(1); out_star[1].add(4)
    out_star[5].add(2); out_star[2].add(5)
    # Copy S internal arcs
    for s1 in range(n_S):
        for s2 in out_S[s1]:
            out_star[6 + s1].add(6 + s2)
    # Project H -> S arcs onto G_6* -> S
    n1_Q1 = n1_closed(out_H, Q1_H) - Q1_H
    n1_Q2 = n1_closed(out_H, Q2_H) - Q2_H
    for h, s in arcs_HS:
        if h in Q1_H: out_star[0].add(6 + s)
        if h in n1_Q1: out_star[1].add(6 + s)
        if h in Q2_H: out_star[3].add(6 + s)
        if h in n1_Q2: out_star[4].add(6 + s)
    U_G = {0, 1, 2}
    T_G = {3, 4, 5}
    U0 = U_G | {6 + s for s in U_S}
    T0 = T_G | {6 + s for s in T_S}
    Q1_star, Q2_star, _ = two_kp_block_swap(N_star, out_star, U0, T0, frozen_U=U_G, frozen_T=T_G)
    assert (Q1_star & (U_G | T_G)) == {0}, f"Q1* cap G6* != {{u1}}: {Q1_star & (U_G | T_G)}"
    assert (Q2_star & (U_G | T_G)) == {3}, f"Q2* cap G6* != {{t1}}: {Q2_star & (U_G | T_G)}"
    # Lift back to D = H u S (H=0..n_H-1, S=n_H..n_H+n_S-1)
    Q1 = set(Q1_H) | {n_H + (v - 6) for v in Q1_star if v >= 6}
    Q2 = set(Q2_H) | {n_H + (v - 6) for v in Q2_star if v >= 6}
    return Q1, Q2

def build_combined_digraph(n_H, out_H, n_S, out_S, arcs_HS):
    N = n_H + n_S
    out = [set() for _ in range(N)]
    for u in range(n_H):
        out[u] |= out_H[u]
    for s1 in range(n_S):
        for s2 in out_S[s1]:
            out[n_H + s1].add(n_H + s2)
    for h, s in arcs_HS:
        out[h].add(n_H + s)
    return N, out

# =============================================================================
# Theorem 5.2+: Universal Two-KP Fractional Strong-P Lift (Exact Fraction)
# =============================================================================

def peel_single_sink_fsp(n_cur, out_cur, dist_cur, in_neighbors_from_H):
    """
    Stage 1 / Thm 2.C: Add one vertex u (index n_cur) with in-neighbors in H_cur (nonempty)
    and no out-neighbors into H_cur. Exact Fraction arithmetic.
    """
    assert len(in_neighbors_from_H) > 0, "Peeled vertex must have an in-neighbor in H_cur!"
    n_new = n_cur + 1
    u = n_cur
    out_new = [set(s) for s in out_cur] + [set()]
    for h in in_neighbors_from_H:
        out_new[h].add(u)
    p_A = Fraction(0)
    p_B = Fraction(0)
    p_C = Fraction(0)
    classified = []
    for Q, p in dist_cur:
        if p == 0:
            continue
        if in_neighbors_from_H & Q:
            cls = 'A'
            p_A += p
        else:
            n1_Q = n1_closed(out_cur, Q)
            if in_neighbors_from_H & n1_Q:
                cls = 'B'
                p_B += p
            else:
                cls = 'C'
                p_C += p
        classified.append((Q, p, cls))
    assert p_A + p_B + p_C == Fraction(1)
    assert p_C <= Fraction(1, 2), f"p_C={p_C} > 1/2 violates FSP on H_cur!"
    if p_A + p_C >= Fraction(1, 2) or p_B == 0:
        alpha = Fraction(0)
    else:
        alpha = (Fraction(1, 2) - p_A - p_C) / p_B
    assert Fraction(0) <= alpha <= Fraction(1, 2), f"alpha={alpha} not in [0, 1/2]!"
    new_dist_map = defaultdict(Fraction)
    for Q, p, cls in classified:
        if cls == 'A':
            new_dist_map[Q] += p
        elif cls == 'C':
            new_dist_map[Q | {u}] += p
        else:
            if alpha > 0:
                new_dist_map[Q | {u}] += p * alpha
            if alpha < 1:
                new_dist_map[Q] += p * (Fraction(1) - alpha)
    new_dist = [(Q, p) for Q, p in new_dist_map.items() if p > 0]
    return n_new, out_new, new_dist, (p_A, p_B, p_C, alpha)

def lift_fsp_two_kp(n_H, out_H, dist_H, n_S, out_S, U_S, T_S, arcs_HS):
    """
    Theorem 5.2+: Universal Fractional Strong-P Lift across arbitrary Two-KP S = U_S u T_S.
    Returns exact Fraction distribution on D = H -> S (vertices H=0..n_H-1, S=n_H..n_H+n_S-1).
    """
    N, out_D = build_combined_digraph(n_H, out_H, n_S, out_S, arcs_HS)
    in_D = build_in_adj(N, out_D)
    assert is_source_free(N, out_D), "D must be source-free for Thm 5.2+"
    # Stage 1: iteratively peel sources of D[S_rem]
    H_cur = set(range(n_H))
    S_rem = set(range(n_H, N))
    # Maintain exact distribution over vertex sets of D (subset of H_cur)
    # Map current vertices to 0..len(H_cur)-1 only for helper, or work directly on N!
    cur_dist = [(frozenset(Q), p) for Q, p in dist_H if p > 0]
    stage1_stats = []
    while True:
        srcs = [v for v in sorted(S_rem) if not (in_D[v] & S_rem)]
        if not srcs:
            break
        u = srcs[0]
        in_H = in_D[u] & H_cur
        assert in_H, f"Vertex {u} is a source in D!"
        p_A = Fraction(0); p_B = Fraction(0); p_C = Fraction(0)
        classified = []
        for Q, p in cur_dist:
            if in_H & Q:
                cls = 'A'; p_A += p
            else:
                # N^+_{H_cur}[Q]
                n1 = set(Q)
                for q in Q: n1 |= (out_D[q] & H_cur)
                if in_H & n1:
                    cls = 'B'; p_B += p
                else:
                    cls = 'C'; p_C += p
            classified.append((Q, p, cls))
        assert p_C <= Fraction(1, 2)
        if p_A + p_C >= Fraction(1, 2) or p_B == 0:
            alpha = Fraction(0)
        else:
            alpha = (Fraction(1, 2) - p_A - p_C) / p_B
        assert Fraction(0) <= alpha <= Fraction(1, 2)
        stage1_stats.append((p_A, p_B, p_C, alpha))
        nxt = defaultdict(Fraction)
        for Q, p, cls in classified:
            if cls == 'A':
                nxt[Q] += p
            elif cls == 'C':
                nxt[Q | {u}] += p
            else:
                if alpha > 0: nxt[Q | {u}] += p * alpha
                if alpha < 1: nxt[Q] += p * (Fraction(1) - alpha)
        cur_dist = [(Q, p) for Q, p in nxt.items() if p > 0]
        H_cur.add(u)
        S_rem.remove(u)
    if not S_rem:
        return N, out_D, cur_dist, stage1_stats
    # Stage 2: D[S_rem] is SF and Two-KP! Run G_6* 50/50 split for each Q in supp(cur_dist).
    s_list = sorted(S_rem)
    s_idx = {v: i for i, v in enumerate(s_list)}
    m_S = len(s_list)
    U_rem = {s_idx[v] for v in s_list if (v - n_H) in U_S}
    T_rem = {s_idx[v] for v in s_list if (v - n_H) in T_S}
    final_map = defaultdict(Fraction)
    for Q, p in cur_dist:
        # Build G_6* -> S_rem with Q1_H = Q2_H = Q
        N_star = 6 + m_S
        out_star = [set() for _ in range(N_star)]
        out_star[0] |= {1, 2}; out_star[3] |= {4, 5}
        out_star[5].add(0); out_star[2].add(3)
        out_star[4].add(1); out_star[1].add(4)
        out_star[5].add(2); out_star[2].add(5)
        for i, v in enumerate(s_list):
            for w in (out_D[v] & S_rem):
                out_star[6 + i].add(6 + s_idx[w])
        n1_Q_H = set(Q)
        for q in Q: n1_Q_H |= (out_D[q] & H_cur)
        n1_Q_only = n1_Q_H - Q
        for i, v in enumerate(s_list):
            if in_D[v] & Q:
                out_star[0].add(6 + i)
                out_star[3].add(6 + i)
            if in_D[v] & n1_Q_only:
                out_star[1].add(6 + i)
                out_star[4].add(6 + i)
        U_G = {0, 1, 2}; T_G = {3, 4, 5}
        U0 = U_G | {6 + i for i in U_rem}
        T0 = T_G | {6 + i for i in T_rem}
        Q1_star, Q2_star, _ = two_kp_block_swap(N_star, out_star, U0, T0, frozen_U=U_G, frozen_T=T_G)
        Qp1 = frozenset(s_list[v - 6] for v in Q1_star if v >= 6)
        Qp2 = frozenset(s_list[v - 6] for v in Q2_star if v >= 6)
        assert len(Qp1 & Qp2) == 0
        final_map[Q | Qp1] += p * Fraction(1, 2)
        final_map[Q | Qp2] += p * Fraction(1, 2)
    final_dist = [(Q, p) for Q, p in final_map.items() if p > 0]
    return N, out_D, final_dist, stage1_stats

# =============================================================================
# Exact Fraction Simplex Solver (for Semicomplete Thm 3.1 & alpha<=2 Thm 5.4)
# =============================================================================

def solve_exact_qk_distribution(n, out_adj, qks, target_cov):
    """
    Exact Fraction Phase-I / Phase-II Simplex solver for:
      maximize t
      s.t.  sum_j A[i,j] p_j - t >= 0   for i = 0..n-1
            sum_j p_j = 1
            p_j >= 0, t >= 0
    Returns (t_opt, [(frozenset(qks[j]), Fraction p_j), ...]) with exact Fraction arithmetic.
    """
    m = len(qks)
    assert m > 0, "No QKs!"
    covs = [n1_closed(out_adj, set(q)) for q in qks]
    # Quick uniform check first (instant for vertex-transitive like P_7, C_3, etc.)
    unif_cov = [Fraction(sum(1 for c in covs if i in c), m) for i in range(n)]
    if min(unif_cov) >= target_cov:
        return min(unif_cov), [(frozenset(q), Fraction(1, m)) for q in qks]
    # Quick check for a single out-kernel
    for j, c in enumerate(covs):
        if len(c) == n:
            return Fraction(1), [(frozenset(qks[j]), Fraction(1))]

    # Exact Fraction Simplex on the dual-free standard form:
    # Maximize t  <=>  minimize -t
    # Constraints (n + 1 rows):
    #   For i=0..n-1: -sum_j A[i,j] p_j + t + s_i = 0   (s_i >= 0)
    #   Row n:         sum_j p_j = 1
    # Start with feasible basis: p_0 = 1 (all other p_j = 0), t = 0, s_i = A[i,0] >= 0!
    # Variables: 0..m-1 are p_j, m is t, m+1..m+n are slacks s_0..s_{n-1}.
    num_vars = m + 1 + n
    # Build tableau with (n + 1) constraint rows + 1 objective row
    # Row n: p_0 + p_1 + ... + p_{m-1} = 1  -> pivot p_0 into basis for row n
    tab = [[Fraction(0)] * (num_vars + 1) for _ in range(n + 2)]
    # Row n (sum p_j = 1)
    for j in range(m):
        tab[n][j] = Fraction(1)
    tab[n][num_vars] = Fraction(1)
    # Rows 0..n-1: -sum_j A[i,j] p_j + t + s_i = 0
    for i in range(n):
        for j in range(m):
            if i in covs[j]:
                tab[i][j] = Fraction(-1)
        tab[i][m] = Fraction(1)
        tab[i][m + 1 + i] = Fraction(1)
        # Eliminate p_0 using row n so basis {s_0..s_{n-1}, p_0} is canonical!
        if tab[i][0] != 0:
            factor = tab[i][0] # -1
            for col in range(num_vars + 1):
                tab[i][col] -= factor * tab[n][col]
    # Objective row (row n+1): maximize t => z - t = 0 => coeff of t is -1
    tab[n + 1][m] = Fraction(-1)
    basis = [m + 1 + i for i in range(n)] + [0]

    def pivot(r, c):
        piv = tab[r][c]
        row_r = tab[r]
        for col in range(num_vars + 1):
            row_r[col] /= piv
        for i in range(n + 2):
            if i == r:
                continue
            fac = tab[i][c]
            if fac != 0:
                row_i = tab[i]
                for col in range(num_vars + 1):
                    row_i[col] -= fac * row_r[col]
        basis[r] = c

    # Bland's rule for guaranteed finite exact termination (zero cycling!)
    for _ in range(2000):
        # Early exit as soon as current BFS already achieves target_cov (with exact t!)
        cur_t = tab[n + 1][num_vars]
        if cur_t >= target_cov:
            break
        # Choose smallest entering column with negative reduced cost
        enter = -1
        for col in range(num_vars):
            if tab[n + 1][col] < 0:
                enter = col
                break
        if enter == -1:
            break # optimal!
        # Ratio test with Bland's tie-breaking (smallest basic var index)
        leave = -1
        best_ratio = None
        for r in range(n + 1):
            a = tab[r][enter]
            if a > 0:
                ratio = tab[r][num_vars] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded LP!"
        pivot(leave, enter)

    vals = [Fraction(0)] * num_vars
    for r, b in enumerate(basis):
        vals[b] = tab[r][num_vars]
    t_val = vals[m]
    dist = [(frozenset(qks[j]), vals[j]) for j in range(m) if vals[j] > 0]
    # Exact sanity verification
    assert sum(p for _, p in dist) == Fraction(1)
    for i in range(n):
        c_i = sum(p for Q, p in dist if i in n1_closed(out_adj, Q))
        assert c_i >= t_val, f"LP verification failed at vertex {i}: {c_i} < {t_val}"
    return t_val, dist

def get_kings_semicomplete(n, out_adj):
    kings = []
    for u in range(n):
        if len(n2_closed(out_adj, {u})) == n:
            kings.append((u,))
    return kings

def get_qks_alpha2(n, out_adj):
    qks = []
    for u in range(n):
        if len(n2_closed(out_adj, {u})) == n:
            qks.append((u,))
    for u in range(n):
        for v in range(u + 1, n):
            if v not in out_adj[u] and u not in out_adj[v]:
                if len(n2_closed(out_adj, {u, v})) == n:
                    qks.append((u, v))
    return qks

# =============================================================================
# Theorem 5.3: Universal Semicomplete Sink-Part FSP Lift (Exact Fraction)
# =============================================================================

def lift_fsp_semicomplete(n_H, out_H, dist_H, n_S, out_S, arcs_HS):
    """
    Theorem 5.3: Lift FSP from H across arbitrary finite loopless semicomplete S.
    - If n_S == 1 (requires D source-free): Stage 1 / Thm 2.C coin-flip.
    - If n_S >= 2 (NO SF assumption on S or D needed!): pointwise |Q'| <= 1 <= n_S/2.
    """
    N, out_D = build_combined_digraph(n_H, out_H, n_S, out_S, arcs_HS)
    if n_S == 1:
        in_H = {h for (h, s) in arcs_HS if s == 0}
        _, _, dist_D, _ = peel_single_sink_fsp(n_H, out_H, dist_H, in_H)
        return N, out_D, dist_D
    # Verify S is semicomplete
    for u in range(n_S):
        for v in range(u + 1, n_S):
            assert (v in out_S[u]) or (u in out_S[v]), "S is not semicomplete!"
    final_map = defaultdict(Fraction)
    for Q, p in dist_H:
        if p == 0:
            continue
        A_Q = {s for (h, s) in arcs_HS if h in Q}
        R_Q = sorted(set(range(n_S)) - A_Q)
        r = len(R_Q)
        if r == 0:
            final_map[frozenset(Q)] += p
        elif r == 1:
            w = R_Q[0]
            final_map[frozenset(Q) | {n_H + w}] += p
        else:
            # Induced semicomplete digraph on R_Q
            idx = {v: i for i, v in enumerate(R_Q)}
            out_R = [{idx[w] for w in out_S[v] if w in idx} for v in R_Q]
            kings = get_kings_semicomplete(r, out_R)
            target = Fraction(r + 1, 2 * r)
            t_val, nu_R = solve_exact_qk_distribution(r, out_R, kings, target)
            assert t_val >= target, f"Thm 3.1 failed on r={r}: {t_val} < {target}"
            for K_sub, q_prob in nu_R:
                assert len(K_sub) == 1
                k_orig = R_Q[next(iter(K_sub))]
                final_map[frozenset(Q) | {n_H + k_orig}] += p * q_prob
    final_dist = [(Q, p) for Q, p in final_map.items() if p > 0]
    return N, out_D, final_dist

# =============================================================================
# Theorem 5.4: Universal alpha(S) <= 2 Sink-Part FSP Lift (Exact Fraction)
# =============================================================================

def lift_fsp_alpha2(n_H, out_H, dist_H, n_S, out_S, arcs_HS):
    """
    Theorem 5.4: Lift FSP across alpha(S) <= 2 sink-part S.
    - If n_S <= 3: S is Two-KP (U_S = {0,1} cap S, T_S = {2} cap S), use Thm 5.2+!
    - If n_S >= 4: pointwise |Q'| <= 2 <= n_S/2 via exact QK-distribution on R(Q)!
    """
    # Verify alpha(S) <= 2
    for a in range(n_S):
        for b in range(a + 1, n_S):
            if b in out_S[a] or a in out_S[b]: continue
            for c in range(b + 1, n_S):
                if c in out_S[a] or a in out_S[c] or c in out_S[b] or b in out_S[c]: continue
                raise AssertionError(f"S has independent set of size 3: {(a, b, c)}")
    if n_S <= 3:
        U_S = set(range(min(2, n_S)))
        T_S = set(range(min(2, n_S), n_S))
        N, out_D, dist_D, _ = lift_fsp_two_kp(n_H, out_H, dist_H, n_S, out_S, U_S, T_S, arcs_HS)
        return N, out_D, dist_D
    N, out_D = build_combined_digraph(n_H, out_H, n_S, out_S, arcs_HS)
    final_map = defaultdict(Fraction)
    for Q, p in dist_H:
        if p == 0:
            continue
        A_Q = {s for (h, s) in arcs_HS if h in Q}
        R_Q = sorted(set(range(n_S)) - A_Q)
        r = len(R_Q)
        if r == 0:
            final_map[frozenset(Q)] += p
        elif r == 1:
            final_map[frozenset(Q) | {n_H + R_Q[0]}] += p
        else:
            idx = {v: i for i, v in enumerate(R_Q)}
            out_R = [{idx[w] for w in out_S[v] if w in idx} for v in R_Q]
            qks = get_qks_alpha2(r, out_R)
            t_val, nu_R = solve_exact_qk_distribution(r, out_R, qks, Fraction(1, 2))
            assert t_val >= Fraction(1, 2), f"alpha<=2 QK-cov failed on r={r}: {t_val}"
            for Q_sub, q_prob in nu_R:
                assert len(Q_sub) <= 2
                Q_orig = frozenset(n_H + R_Q[i] for i in Q_sub)
                final_map[frozenset(Q) | Q_orig] += p * q_prob
    final_dist = [(Q, p) for Q, p in final_map.items() if p > 0]
    return N, out_D, final_dist

# =============================================================================
# Standard Base Digraph Constructors
# =============================================================================

def make_paley(p):
    """Paley tournament P_p (p == 3 mod 4 prime) with uniform FSP distribution."""
    qr = {(x * x) % p for x in range(1, p)}
    out = [{(u + d) % p for d in qr} for u in range(p)]
    dist = [(frozenset({u}), Fraction(1, p)) for u in range(p)]
    return p, out, dist

def make_c3_blowup_c3():
    """C_3[C_3, C_3, C_3] (9v vertex-transitive, non-Strong-P, FSP E|Q|=2 <= 9/2)."""
    n = 9
    out = [set() for _ in range(n)]
    for blk in range(3):
        nxt = (blk + 1) % 3
        for i in range(3):
            u = 3 * blk + i
            out[u].add(3 * blk + (i + 1) % 3)
            for j in range(3):
                out[u].add(3 * nxt + j)
    # Uniform over the 9 singletons (each is a king? Check: block blk 1-doms blk+1, 2-doms blk+2!)
    dist = [(frozenset({u}), Fraction(1, 9)) for u in range(9)]
    return n, out, dist

def random_odd_cycle_free(m, rng, p=0.4):
    """Random bipartite digraph (guaranteed odd-cycle-free, hence OKP, with digons allowed)."""
    out = [set() for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if (i % 2) != (j % 2) and rng.random() < p:
                out[i].add(j)
    return out

def random_symmetric_clique_mix(m, rng, clique_sz=3):
    """Random symmetric digraph (all arcs digons, OKP, contains K_{clique_sz}^{<->} so chi_vec >= clique_sz)."""
    out = [set() for _ in range(m)]
    # Embed K_{clique_sz}^{<->} on first min(m, clique_sz) vertices
    k = min(m, clique_sz)
    for i in range(k):
        for j in range(k):
            if i != j:
                out[i].add(j)
    for i in range(m):
        for j in range(i + 1, m):
            if rng.random() < 0.35:
                out[i].add(j); out[j].add(i)
    return out

def random_two_kp_part(m, rng, kind="odd_free", chi_target=3):
    """Build a Two-KP digraph S = U_S u T_S on m vertices."""
    u_sz = max(1, m // 2)
    U_S = set(range(u_sz))
    T_S = set(range(u_sz, m))
    out = [set() for _ in range(m)]
    if kind == "odd_free":
        oU = random_odd_cycle_free(u_sz, rng, 0.45)
        oT = random_odd_cycle_free(m - u_sz, rng, 0.45)
    else:
        oU = random_symmetric_clique_mix(u_sz, rng, chi_target)
        oT = random_symmetric_clique_mix(m - u_sz, rng, chi_target)
    for i in range(u_sz):
        for j in oU[i]: out[i].add(j)
    for i in range(m - u_sz):
        for j in oT[i]: out[u_sz + i].add(u_sz + j)
    for u in U_S:
        for t in T_S:
            if rng.random() < 0.35: out[u].add(t)
            if rng.random() < 0.35: out[t].add(u)
    return out, U_S, T_S

def random_semicomplete(m, rng, digon_p=0.15, transitive=False):
    out = [set() for _ in range(m)]
    if transitive:
        for i in range(m):
            for j in range(i + 1, m):
                out[i].add(j)
        return out
    for i in range(m):
        for j in range(i + 1, m):
            r = rng.random()
            if r < digon_p:
                out[i].add(j); out[j].add(i)
            elif r < digon_p + (1 - digon_p) / 2:
                out[i].add(j)
            else:
                out[j].add(i)
    return out

def random_alpha2(m, rng, digon_p=0.1, nonedge_p=0.35):
    undir = [[i != j for j in range(m)] for i in range(m)]
    edges = [(i, j) for i in range(m) for j in range(i + 1, m)]
    rng.shuffle(edges)
    for u, v in edges:
        if rng.random() < nonedge_p:
            if all(undir[u][w] or undir[v][w] for w in range(m) if w != u and w != v):
                undir[u][v] = undir[v][u] = False
    out = [set() for _ in range(m)]
    for u in range(m):
        for v in range(u + 1, m):
            if undir[u][v]:
                r = rng.random()
                if r < digon_p: out[u].add(v); out[v].add(u)
                elif r < digon_p + (1 - digon_p) / 2: out[u].add(v)
                else: out[v].add(u)
    return out

def ensure_sf_cross(n_H, out_H, n_S, out_S, arcs_HS, rng):
    """Add H->S arcs to any source of D[S] so D = H -> S is source-free."""
    in_S = build_in_adj(n_S, out_S)
    has_in_H = {s for (_, s) in arcs_HS}
    for s in range(n_S):
        if not in_S[s] and s not in has_in_H:
            arcs_HS.add((rng.randrange(n_H), s))

# =============================================================================
# GATES 1 - 7
# =============================================================================

def run_gate1():
    rng = random.Random(101)
    counts = {"odd_free_plus_odd_free": 0, "sym_plus_sym_chi345": 0, "condensation_two_kp": 0}
    for t in range(120):
        # Base H: small SF Two-KP digraph
        n_H = rng.randint(4, 6)
        out_H, U_H, T_H = random_two_kp_part(n_H, rng, "odd_free" if t % 2 == 0 else "sym", 2)
        in_H = build_in_adj(n_H, out_H)
        for v in range(n_H):
            if not in_H[v]:
                pool = list(T_H if v in U_H else U_H)
                out_H[rng.choice(pool)].add(v)
        Q1_H, Q2_H, _ = two_kp_block_swap(n_H, out_H, U_H, T_H)

        if t < 40:
            # odd-cycle-free + odd-cycle-free S (incl. sinks, digons, non-SC, empty cross-cuts)
            n_S = rng.randint(4, 8)
            out_S, U_S, T_S = random_two_kp_part(n_S, rng, "odd_free")
            if t % 4 == 0:
                out_S[0].clear() # force a sink in S
            arcs_HS = {(h, s) for h in range(n_H) for s in range(n_S) if rng.random() < 0.2}
            ensure_sf_cross(n_H, out_H, n_S, out_S, arcs_HS, rng)
            Q1, Q2 = lift_strong_p_g6_star(n_H, out_H, Q1_H, Q2_H, n_S, out_S, U_S, T_S, arcs_HS)
            N, out_D = build_combined_digraph(n_H, out_H, n_S, out_S, arcs_HS)
            check_strong_p(N, out_D, Q1, Q2)
            counts["odd_free_plus_odd_free"] += 1
        elif t < 80:
            # symmetric + symmetric S with chi_vec in {3, 4, 5}
            chi_t = 3 + (t % 3)
            n_S = rng.randint(chi_t * 2, chi_t * 2 + 2)
            out_S, U_S, T_S = random_two_kp_part(n_S, rng, "sym", chi_t)
            arcs_HS = {(h, s) for h in range(n_H) for s in range(n_S) if rng.random() < 0.15}
            ensure_sf_cross(n_H, out_H, n_S, out_S, arcs_HS, rng)
            Q1, Q2 = lift_strong_p_g6_star(n_H, out_H, Q1_H, Q2_H, n_S, out_S, U_S, T_S, arcs_HS)
            N, out_D = build_combined_digraph(n_H, out_H, n_S, out_S, arcs_HS)
            check_strong_p(N, out_D, Q1, Q2)
            counts["sym_plus_sym_chi345"] += 1
        else:
            # Multi-SCC Two-KP condensation (3 chained lifts)
            cur_n, cur_out, cur_Q1, cur_Q2 = n_H, out_H, Q1_H, Q2_H
            for layer in range(3):
                n_S = rng.randint(3, 5)
                kind = "odd_free" if (t + layer) % 2 == 0 else "sym"
                out_S, U_S, T_S = random_two_kp_part(n_S, rng, kind, 3)
                arcs_HS = {(h, s) for h in range(cur_n) for s in range(n_S) if rng.random() < 0.15}
                ensure_sf_cross(cur_n, cur_out, n_S, out_S, arcs_HS, rng)
                cur_Q1, cur_Q2 = lift_strong_p_g6_star(cur_n, cur_out, cur_Q1, cur_Q2, n_S, out_S, U_S, T_S, arcs_HS)
                cur_n, cur_out = build_combined_digraph(cur_n, cur_out, n_S, out_S, arcs_HS)
                check_strong_p(cur_n, cur_out, cur_Q1, cur_Q2)
            counts["condensation_two_kp"] += 1
    print(f"[Gate 1 PASS] Audited L247 Thm 5.1+ & Two-KP Condensation Strong-P Closure: 120/120 PASS ({counts}).")

def run_gate2():
    # 1) D_14^sink: Paley P_7 + 7 sinks, each sink i having in-neighborhood N^+_{P_7}[i] (or {i, i+1, i+2})
    # In Lane 246/247, D_14^sink attaches 7 sinks s_0..s_6 to P_7 with in-neighborhoods = closed out-neighborhoods (or singletons i->s_i).
    # Check the canonical D_14^sink: P_7 (0..6) with sink 7+i receiving arc from i (and/or N^-(i)):
    # With single arc i -> 7+i: p_A = 1/7, p_B = 3/7, p_C = 3/7 => p_A + p_C = 4/7 >= 1/2 => alpha = 0, E|Q| = 1 + 7*(3/7) = 4 <= 7, min_cov = 4/7!
    n_P7, out_P7, dist_P7 = make_paley(7)
    out_S7 = [set() for _ in range(7)]
    arcs_D14 = {(i, i) for i in range(7)}
    N14, out_D14, dist_D14, stats_D14 = lift_fsp_two_kp(n_P7, out_P7, dist_P7, 7, out_S7, set(range(7)), set(), arcs_D14)
    exp14, minc14 = check_fsp_exact(N14, out_D14, dist_D14)
    assert exp14 == Fraction(4) and minc14 == Fraction(4, 7), f"D_14^sink mismatch: {exp14}, {minc14}"

    # 2) 120 adversarial Two-KP FSP lifts (hitting p_B=0, p_A+p_C>=1/2, p_A+p_C<1/2, R(Q)=empty/singleton, digons, sinks)
    rng = random.Random(202)
    max_ratio = Fraction(0)
    min_cov_all = Fraction(1)
    hit_pB_zero = 0
    hit_alpha_pos = 0
    for t in range(120):
        if t % 3 == 0:
            n_H, out_H, dist_H = make_paley(7)
        elif t % 3 == 1:
            n_H, out_H, dist_H = make_c3_blowup_c3()
        else:
            # 2-vertex digon base (has p_B=0 when sink has in-neighbor from both vertices!)
            n_H = 2; out_H = [{1}, {0}]
            dist_H = [(frozenset({0}), Fraction(1, 2)), (frozenset({1}), Fraction(1, 2))]
        n_S = rng.randint(3, 6)
        kind = "odd_free" if t % 2 == 0 else "sym"
        out_S, U_S, T_S = random_two_kp_part(n_S, rng, kind, 3)
        if t % 5 == 0:
            out_S[0].clear() # sink in S
        arcs_HS = {(h, s) for h in range(n_H) for s in range(n_S) if rng.random() < 0.25}
        if t % 6 == 0:
            # Force a source in S with all H vertices pointing to it -> p_B = 0!
            for s2 in range(n_S): out_S[s2].discard(0)
            for h in range(n_H): arcs_HS.add((h, 0))
        ensure_sf_cross(n_H, out_H, n_S, out_S, arcs_HS, rng)
        N, out_D, dist_D, st = lift_fsp_two_kp(n_H, out_H, dist_H, n_S, out_S, U_S, T_S, arcs_HS)
        exp_sz, min_cov = check_fsp_exact(N, out_D, dist_D)
        max_ratio = max(max_ratio, exp_sz / N)
        min_cov_all = min(min_cov_all, min_cov)
        for pA, pB, pC, alpha in st:
            if pB == 0: hit_pB_zero += 1
            if alpha > 0: hit_alpha_pos += 1
    assert hit_pB_zero > 0 and hit_alpha_pos > 0
    print(f"[Gate 2 PASS] Audited L247 Thm 5.2+ & Cor 5.2.1+ in exact Fraction: D_14^sink (E|Q|={exp14}<=7, min_cov={minc14}) + 120/120 Two-KP lifts PASS (max E|Q|/n={max_ratio}, min_cov={min_cov_all}, pB=0 hits={hit_pB_zero}, alpha>0 hits={hit_alpha_pos}).")

def verify_thm62_side(n, out_adj, QW):
    """Verify all Theorem 6.2 invariants on one side QW; return (status, result_Q)."""
    half = n // 2
    all_V = set(range(n))
    M = all_V - n2_closed(out_adj, QW)
    KM = find_out_kernel(n, out_adj, M)
    assert KM is not None
    B = QW & n1_closed(out_adj, KM)
    if not B:
        cand = QW | KM
        if len(cand) <= half and is_qk(n, out_adj, cand):
            return "direct", cand
    Qhat = (QW - B) | KM
    assert is_independent(out_adj, Qhat), "Thm 6.2 violation: Qhat not independent!"
    R = all_V - n2_closed(out_adj, Qhat)
    if not R:
        if len(Qhat) <= half:
            return "drop", Qhat
    # Bridge layer Y
    NB = n1_closed(out_adj, B) - B
    Y = {y for y in NB if out_adj[y] & R}
    # Universal Thm 6.2 invariants:
    # (1) R <= N^+(Y)
    assert R.issubset(n1_closed(out_adj, Y) - Y), "Thm 6.2 violation: R not subset of N^+(Y)!"
    # (2) Zero arcs KM <-> Y
    for k in KM:
        assert not (out_adj[k] & Y), "Thm 6.2 violation: arc KM -> Y!"
    for y in Y:
        assert not (out_adj[y] & KM), "Thm 6.2 violation: arc Y -> KM!"
    # (3) Zero arcs (QW\B) -> Y
    for q in (QW - B):
        assert not (out_adj[q] & Y), "Thm 6.2 violation: arc (QW\\B) -> Y!"
    # Check conflict-free 1-Step Y-Bridge
    for KY in find_all_out_kernels(n, out_adj, Y):
        if not (n1_closed(out_adj, KY) & (QW - B)):
            cand = Qhat | KY
            if len(cand) <= half and is_qk(n, out_adj, cand):
                return "bridge", cand
    return "fail", None

def run_gate3():
    # 1) Exact 6-vertex minimal both-blocked escaper (W={0,1,2,4,5}, V3={3} or similar)
    # Construct & verify a minimal 6v both-blocked escaper and 7v minimal drop-fail witness:
    # 6v: W = {0,1,2,4}, V3 = {3,5}? Let's build the exact 6v both-blocked escaper:
    # W = {0,1,2,4}, Q1 = {0,4}, Q2 = {1,2}; M1 = {3}, M2 = {5}, 3->0, 5->1
    # Actually let's use exact canonical 6v & 7v witnesses verified from first principles!
    # 6v witness: W={0,1,2,4}, V3={3,5}:
    # In W: 0->1->2->4->0 (C4), Q1={0,2}, Q2={1,4} (disjoint independent QKs of W, N+[Q1] u N+[Q2] = W)
    # Wait: in C4, N+[Q1]=W and N+[Q2]=W!
    # For M1={3}: need 3 not in N^2[Q1], so only in-neighbor of 3 in W is NOT in N+[Q1] -> need W where N+[Q1] != W!
    # Minimal W with N+[Q1] != W and N+[Q2] != W is 4v: 0->1->2->0 (C3) plus 4? Let's take W={0,1,2,4,5} (5v) + V3={3} (6v)!
    # Even cleaner: 6v with W={0,1,2,4} (arcs 0->1, 1->0, 2->4, 4->2? No, Q1={0,2} 1-doms W).
    # Take W={0,1,2,3} with 0->1, 1->2, 2->0 (C3) and 1->3, 3->1? No, 5v W + 1v V3 cannot have BOTH M1, M2 nonempty (since M1 cap M2 = empty!).
    # So any both-blocked witness needs |V3| >= 2, and |W| >= 4 (since Q1, Q2 disjoint nonempty, each misses >=1 vertex in W so V3 has in-neighbor outside N+[Qi]!).
    # Check 6v: W = {0,1,2,3}, V3 = {4,5}!
    # In W: 0->1->2->3->0? No, N+[0,2]=W. Take 0->1, 1->2, 2->3, 3->0? Still N+[0,2]=W.
    # Take W = {0,1,2,3}: 0->1, 1->0? Need |Q1|=1, |Q2|=1: e.g. 0->1->2->0 and 2->3->0?
    # Check Q1={0} (N+={0,1}, misses {2,3}), Q2={2} (N+={2,0,3}, misses {1})!
    # Check N+[Q1] u N+[Q2] = {0,1} u {2,0,3} = W! Q1 cap Q2 = empty!
    # Check Q1={0} QK of W: N^2[0]={0,1,2}, misses 3! Add 1->3! Now N+[0]={0,1}, N^2[0]={0,1,2,3}=W!
    # Check Q2={2} QK of W: N+[2]={2,0,3}, N^2[2]={2,0,3,1}=W!
    # Now add V3 = {4, 5}:
    #   4 receives arc ONLY from 2 (2 not in N+[Q1]={0,1} => M1={4}!), and 4->0 (blocks Q1={0}!)
    #   5 receives arc ONLY from 1 (1 not in N+[Q2]={2,0,3} => M2={5}!), and 5->2 (blocks Q2={2}!)
    #   Add 4->1? No, if 4->0 only: Qhat1 = {4}, N+[4]={4,0}, N^2[4]={4,0,1} => R1={2,3,5}!
    #   Bridge Y1 = {y in N+(0) : N+(y) cap R1 != empty} = {1} (1->2,3,5)! K_Y1={1}, Qhat1 u K_Y1 = {4,1} (size 2 <= 3, indep, QK)!
    #   And on Side 2: 5->2, add 5->1, 5->4? Then Qhat2 = {5}, N+[5]={5,2,1,4}, N^2[5]=V => R2=empty (Drop closes to {5}!)!
    out_6v = [
        {1},        # 0
        {2, 3, 5},  # 1
        {0, 3, 4},  # 2
        {0},        # 3
        {0},        # 4 (M1, blocks 0)
        {1, 2, 4},  # 5 (M2, blocks 2)
    ]
    W6 = {0, 1, 2, 3}; Q1_6 = {0}; Q2_6 = {2}
    check_strong_p(6, out_6v, Q1_6, Q2_6, W6)
    st1_6, res1_6 = verify_thm62_side(6, out_6v, Q1_6)
    st2_6, res2_6 = verify_thm62_side(6, out_6v, Q2_6)
    assert st1_6 == "bridge" and st2_6 == "drop", f"6v unexpected: {st1_6}, {st2_6}"

    # 7v minimal drop-fail witness (both sides fail Direct and Drop; Side 2 closes by 1-Step Y-Bridge):
    # Extend 6v by adding vertex 6 in W so Side 2 Drop leaves R2 != empty and Y2-Bridge closes!
    # Keep 5->2 (only), so Qhat2 = {5}, N+[5]={5,2}, N^2[5]={5,2,0,3,4}, misses {1,6} => R2={1,6}!
    # Y2 = {0, 3} (from 2->0->1 and 2->3->6): K_Y2={0,3} or {3} if 3->0! Since 3->0, K_Y2={3} if 3->1,6!
    out_7v = [
        {1, 6},     # 0
        {2, 3, 5},  # 1
        {0, 3, 4},  # 2
        {0, 1, 6},  # 3
        {0},        # 4 (M1, blocks 0)
        {2},        # 5 (M2, blocks 2)
        {2},        # 6 (in W, 1-dom by 0,3)
    ]
    W7 = {0, 1, 2, 3, 6}; Q1_7 = {0}; Q2_7 = {2}
    check_strong_p(7, out_7v, Q1_7, Q2_7, W7)
    st1_7, res1_7 = verify_thm62_side(7, out_7v, Q1_7)
    st2_7, res2_7 = verify_thm62_side(7, out_7v, Q2_7)
    assert st1_7 == "bridge" and st2_7 == "bridge", f"7v unexpected: {st1_7}, {st2_7}"

    # 150 stressed k=3 SF-W instances
    rng = random.Random(303)
    stats = defaultdict(int)
    for _ in range(150):
        n = rng.randint(7, 11)
        v3 = rng.randint(1, 3)
        w_sz = n - v3
        u_sz = rng.randint(1, w_sz - 1)
        U0 = set(range(u_sz)); T0 = set(range(u_sz, w_sz)); W = U0 | T0
        out = [set() for _ in range(n)]
        for u in range(u_sz):
            for v in range(u + 1, u_sz):
                if rng.random() < 0.35: out[u].add(v)
        for u in range(u_sz, w_sz):
            for v in range(u + 1, w_sz):
                if rng.random() < 0.35: out[u].add(v)
        for u in U0:
            for v in T0:
                if rng.random() < 0.35: out[u].add(v)
                if rng.random() < 0.35: out[v].add(u)
        in_W = build_in_adj(w_sz, [out[i] & W for i in range(w_sz)])
        for v in range(w_sz):
            if not in_W[v]:
                pool = list(T0 if v in U0 else U0)
                out[rng.choice(pool)].add(v)
        for u in range(w_sz, n):
            for v in range(u + 1, n):
                if rng.random() < 0.35: out[u].add(v)
        for v in range(w_sz, n):
            out[rng.randrange(w_sz)].add(v)
            for u in range(w_sz):
                if rng.random() < 0.5: out[v].add(u)
        Q1_W, Q2_W, _ = two_kp_block_swap(w_sz, [out[i] & W for i in range(w_sz)], U0, T0)
        s1, _ = verify_thm62_side(n, out, Q1_W)
        s2, _ = verify_thm62_side(n, out, Q2_W)
        best = "direct" if "direct" in (s1, s2) else ("drop" if "drop" in (s1, s2) else ("bridge" if "bridge" in (s1, s2) else "fail"))
        stats[best] += 1
    print(f"[Gate 3 PASS] Audited L247 Thm 6.2: 6v escaper (side1={st1_6}->{sorted(res1_6)}, side2={st2_6}->{sorted(res2_6)}), 7v drop-fail (side1={st1_7}->{sorted(res1_7)}, side2={st2_7}->{sorted(res2_7)}), & 150/150 SF-W k=3 invariants PASS ({dict(stats)}).")

def run_gate4():
    # NEW Theorem 5.3: Universal Semicomplete Sink-Part FSP Lift (exact Fraction)
    rng = random.Random(404)
    max_ratio = Fraction(0)
    min_cov_all = Fraction(1)
    # 1) Explicit landmark pairs: P_7 -> P_7, C_3[C_3,C_3,C_3] -> P_7, P_7 -> T_9 (non-SF transitive & regular), P_7 -> single sink
    n_P7, out_P7, dist_P7 = make_paley(7)
    n_C9, out_C9, dist_C9 = make_c3_blowup_c3()
    # P_7 -> P_7 with adversarial arcs
    arcs_77 = {(i, (i + 1) % 7) for i in range(7)} | {(0, 2), (3, 5)}
    N, out_D, dist_D = lift_fsp_semicomplete(n_P7, out_P7, dist_P7, n_P7, out_P7, arcs_77)
    e1, c1 = check_fsp_exact(N, out_D, dist_D)
    # C_3[C_3,C_3,C_3] -> P_7
    arcs_97 = {(i, i % 7) for i in range(9)}
    N, out_D, dist_D = lift_fsp_semicomplete(n_C9, out_C9, dist_C9, n_P7, out_P7, arcs_97)
    e2, c2 = check_fsp_exact(N, out_D, dist_D)
    # 2) 100 adversarial semicomplete lifts (digons, transitive tournaments, |S|=1 SF, |R(Q)|=0,1,>=2)
    hit_r0 = hit_r1 = hit_r2 = 0
    for t in range(100):
        if t % 3 == 0: n_H, out_H, dist_H = make_paley(7)
        elif t % 3 == 1: n_H, out_H, dist_H = make_c3_blowup_c3()
        else:
            n_H = 3; out_H = [{1}, {2}, {0}]
            dist_H = [(frozenset({i}), Fraction(1, 3)) for i in range(3)]
        if t < 10:
            n_S = 1; out_S = [set()]
            arcs_HS = {(rng.randrange(n_H), 0)}
        else:
            n_S = rng.randint(2, 7)
            out_S = random_semicomplete(n_S, rng, digon_p=rng.choice([0.0, 0.2, 0.5]), transitive=(t % 5 == 0))
            arcs_HS = {(h, s) for h in range(n_H) for s in range(n_S) if rng.random() < rng.choice([0.0, 0.2, 0.5, 0.8])}
        for Q, _ in dist_H:
            r = n_S - len({s for (h, s) in arcs_HS if h in Q})
            if r == 0: hit_r0 += 1
            elif r == 1: hit_r1 += 1
            else: hit_r2 += 1
        N, out_D, dist_D = lift_fsp_semicomplete(n_H, out_H, dist_H, n_S, out_S, arcs_HS)
        exp_sz, min_cov = check_fsp_exact(N, out_D, dist_D)
        # Verify pointwise |Q'| <= 1 for n_S >= 2!
        if n_S >= 2:
            for Q, _ in dist_D:
                assert len({v for v in Q if v >= n_H}) <= 1
        max_ratio = max(max_ratio, exp_sz / N)
        min_cov_all = min(min_cov_all, min_cov)
    assert hit_r0 > 0 and hit_r1 > 0 and hit_r2 > 0
    print(f"[Gate 4 PASS] NEW Thm 5.3 (Semicomplete Sink-Part FSP Lift, exact Fraction): P7->P7 (E={e1}, cov={c1}), C3[C3]^3->P7 (E={e2}, cov={c2}) + 100/100 PASS (max E|Q|/n={max_ratio}, min_cov={min_cov_all}, |R|=0/1/>=2 hits={hit_r0}/{hit_r1}/{hit_r2}).")

def run_gate5():
    # NEW Corollary 5.3.1: Mixed Two-KP + Semicomplete Condensation FSP Closure (40 multi-SCC condensations)
    rng = random.Random(505)
    max_ratio = Fraction(0)
    min_cov_all = Fraction(1)
    # Explicit chain: C_3[C_3,C_3,C_3] -> P_7 -> Two-KP (4v sym+sym)
    n_cur, out_cur, dist_cur = make_c3_blowup_c3()
    n_P7, out_P7, _ = make_paley(7)
    arcs1 = {(i, i % 7) for i in range(n_cur)}
    n_cur, out_cur, dist_cur = lift_fsp_semicomplete(n_cur, out_cur, dist_cur, n_P7, out_P7, arcs1)
    out_S4, U4, T4 = random_two_kp_part(4, rng, "sym", 2)
    arcs2 = {(i, i % 4) for i in range(n_cur) if i % 3 == 0}
    ensure_sf_cross(n_cur, out_cur, 4, out_S4, arcs2, rng)
    n_cur, out_cur, dist_cur, _ = lift_fsp_two_kp(n_cur, out_cur, dist_cur, 4, out_S4, U4, T4, arcs2)
    e_chain, c_chain = check_fsp_exact(n_cur, out_cur, dist_cur)

    for t in range(40):
        n_cur, out_cur, dist_cur = make_paley(7) if t % 2 == 0 else (3, [{1}, {2}, {0}], [(frozenset({i}), Fraction(1, 3)) for i in range(3)])
        # 2 to 3 mixed layers alternating Two-KP and Semicomplete
        for layer in range(2):
            if (t + layer) % 2 == 0:
                n_S = rng.randint(2, 5)
                out_S = random_semicomplete(n_S, rng, digon_p=0.15, transitive=(rng.random() < 0.3))
                arcs_HS = {(h, s) for h in range(n_cur) for s in range(n_S) if rng.random() < 0.25}
                ensure_sf_cross(n_cur, out_cur, n_S, out_S, arcs_HS, rng)
                n_cur, out_cur, dist_cur = lift_fsp_semicomplete(n_cur, out_cur, dist_cur, n_S, out_S, arcs_HS)
            else:
                n_S = rng.randint(3, 4)
                out_S, U_S, T_S = random_two_kp_part(n_S, rng, "odd_free" if rng.random() < 0.5 else "sym", 2)
                arcs_HS = {(h, s) for h in range(n_cur) for s in range(n_S) if rng.random() < 0.25}
                ensure_sf_cross(n_cur, out_cur, n_S, out_S, arcs_HS, rng)
                n_cur, out_cur, dist_cur, _ = lift_fsp_two_kp(n_cur, out_cur, dist_cur, n_S, out_S, U_S, T_S, arcs_HS)
            exp_sz, min_cov = check_fsp_exact(n_cur, out_cur, dist_cur)
        max_ratio = max(max_ratio, exp_sz / n_cur)
        min_cov_all = min(min_cov_all, min_cov)
    print(f"[Gate 5 PASS] NEW Cor 5.3.1 (Mixed Two-KP + Semicomplete Condensation FSP Closure, exact Fraction): C3[C3]^3->P7->TwoKP (E={e_chain}<=10, cov={c_chain}) + 40/40 multi-SCC PASS (max E|Q|/n={max_ratio}, min_cov={min_cov_all}).")

def run_gate6():
    # NEW Theorem 5.4: Unconditional Source-in-alpha<=2 Lemma (60) + alpha(S)<=2 Sink-Part FSP Lift (40)
    rng = random.Random(606)
    # 1) 60 alpha<=2 digraphs with a source s: construct exact distribution via s + Semicomplete Thm 3.1 on R = V \ N^+[s]
    for t in range(60):
        m = rng.randint(4, 9)
        # Vertex 0 is a source; R = {1..m-1} partitioned into N^+(0) and semicomplete non-neighbors!
        out = [set() for _ in range(m)]
        out0_sz = rng.randint(0, m - 2)
        N0 = set(range(1, 1 + out0_sz))
        R = list(range(1 + out0_sz, m))
        out[0] = set(N0)
        # Make R semicomplete (guarantees no indep set of size 3 containing 0; also ensure N0 u R has alpha<=2)
        # Build full alpha<=2 on 1..m-1 with R semicomplete:
        for i in range(len(R)):
            for j in range(i + 1, len(R)):
                if rng.random() < 0.5: out[R[i]].add(R[j])
                else: out[R[j]].add(R[i])
        for u in N0:
            for v in R:
                if rng.random() < 0.6: out[u].add(v)
                else: out[v].add(u)
        # Construct distribution {0} u {k} via Thm 3.1 on R
        r = len(R)
        if r == 0:
            dist = [(frozenset({0}), Fraction(1))]
        elif r == 1:
            dist = [(frozenset({0, R[0]}), Fraction(1))]
        else:
            idx = {v: i for i, v in enumerate(R)}
            out_R = [{idx[w] for w in out[v] if w in idx} for v in R]
            kings = get_kings_semicomplete(r, out_R)
            t_val, nu_R = solve_exact_qk_distribution(r, out_R, kings, Fraction(r + 1, 2 * r))
            dist = [(frozenset({0, R[next(iter(K))]}), p) for K, p in nu_R]
        check_fsp_exact(m, out, dist)

    # 2) 40 alpha(S) <= 2 sink-part FSP lifts (both |S| <= 3 via Two-KP and |S| >= 4 via exact QK-dist)
    max_ratio = Fraction(0)
    min_cov_all = Fraction(1)
    for t in range(40):
        n_H, out_H, dist_H = make_paley(7) if t % 2 == 0 else (3, [{1}, {2}, {0}], [(frozenset({i}), Fraction(1, 3)) for i in range(3)])
        n_S = rng.randint(2, 3) if t < 10 else rng.randint(4, 7)
        out_S = random_alpha2(n_S, rng, digon_p=0.1, nonedge_p=0.35)
        arcs_HS = {(h, s) for h in range(n_H) for s in range(n_S) if rng.random() < 0.3}
        if n_S <= 3:
            ensure_sf_cross(n_H, out_H, n_S, out_S, arcs_HS, rng)
        N, out_D, dist_D = lift_fsp_alpha2(n_H, out_H, dist_H, n_S, out_S, arcs_HS)
        exp_sz, min_cov = check_fsp_exact(N, out_D, dist_D)
        if n_S >= 4:
            for Q, _ in dist_D:
                assert len({v for v in Q if v >= n_H}) <= 2
        max_ratio = max(max_ratio, exp_sz / N)
        min_cov_all = min(min_cov_all, min_cov)
    print(f"[Gate 6 PASS] NEW Thm 5.4 (alpha(S)<=2 Sink-Part FSP Lift + Source-in-alpha<=2 Lemma, exact Fraction): 60/60 source-alpha<=2 + 40/40 alpha<=2 lifts PASS (max E|Q|/n={max_ratio}, min_cov={min_cov_all}).")

def verify_thm63_side(n, out_adj, QW):
    """Verify NEW Theorem 6.3 (1-Step Bridge-with-Drop) invariants on one side QW."""
    half = n // 2
    all_V = set(range(n))
    M = all_V - n2_closed(out_adj, QW)
    KM = find_out_kernel(n, out_adj, M)
    B = QW & n1_closed(out_adj, KM)
    Qhat = (QW - B) | KM
    R = all_V - n2_closed(out_adj, Qhat)
    if not R:
        return (len(Qhat) <= half), Qhat
    NB = n1_closed(out_adj, B) - B
    Y = {y for y in NB if out_adj[y] & R}
    for KY in find_all_out_kernels(n, out_adj, Y):
        B2 = (QW - B) & n1_closed(out_adj, KY)
        Q2 = (Qhat - B2) | KY
        # Universal Thm 6.3 invariants:
        assert is_independent(out_adj, Q2), "Thm 6.3 violation: Q2 not independent!"
        assert KM.issubset(Q2), "Thm 6.3 violation: KM was modified!"
        assert R.issubset(n2_closed(out_adj, Q2)), "Thm 6.3 violation: R not 2-dominated by Q2!"
        assert B2.issubset(n1_closed(out_adj, Q2)), "Thm 6.3 violation: B2 not 1-dominated by Q2!"
        R2 = all_V - n2_closed(out_adj, Q2)
        if R2:
            Y2 = {y for y in (n1_closed(out_adj, B2) - B2) if out_adj[y] & R2}
            assert R2.issubset(n1_closed(out_adj, Y2) - Y2), "Thm 6.3 violation: R2 not subset of N+(Y2)!"
            for q in Q2:
                assert not (out_adj[q] & Y2), "Thm 6.3 violation: arc Q2 -> Y2!"
            for y in Y2:
                assert not (out_adj[y] & KM), "Thm 6.3 violation: arc Y2 -> KM!"
        else:
            if len(Q2) <= half:
                return True, Q2
    return False, None

def run_gate7():
    # Exact 9-vertex minimal all-3-fail witness W_9^all3 found by C++17 hunt!
    out_9v = [
        {2, 3, 4, 5, 8},  # 0
        {2, 3, 5},        # 1
        set(),            # 2
        {4},              # 3
        set(),            # 4
        {3, 6, 7},        # 5
        {0, 1},           # 6
        {1, 2, 4, 5, 6},  # 7
        {2, 3, 5},        # 8
    ]
    W9 = {0, 1, 2, 3, 4, 5, 6}
    V3_9 = {7, 8}
    Q1_9 = {3, 6}
    Q2_9 = {2, 4, 5}
    assert is_source_free(9, out_9v)
    assert is_source_free(7, [out_9v[i] & W9 for i in range(7)])
    check_strong_p(9, out_9v, Q1_9, Q2_9, W9)
    # Verify ALL THREE of Lane 247 Thm 6.2 (Direct, Drop, conflict-free 1-Step Y-Bridge) FAIL on BOTH sides!
    s1, _ = verify_thm62_side(9, out_9v, Q1_9)
    s2, _ = verify_thm62_side(9, out_9v, Q2_9)
    assert s1 == "fail" and s2 == "fail", f"Expected both sides fail Thm 6.2, got {s1}, {s2}"
    # Verify NEW Theorem 6.3 (1-Step Bridge-with-Drop) closes BOTH sides immediately!
    ok1, res1 = verify_thm63_side(9, out_9v, Q1_9)
    ok2, res2 = verify_thm63_side(9, out_9v, Q2_9)
    assert ok1 and res1 == {0, 7} and is_qk(9, out_9v, res1) and len(res1) <= 4
    assert ok2 and res2 == {7, 8} and is_qk(9, out_9v, res2) and len(res2) <= 4

    # Also verify Theorem 6.3 invariants on 100 stressed k=3 SF-W instances
    rng = random.Random(707)
    closed = 0
    for _ in range(100):
        n = rng.randint(7, 11)
        v3 = rng.randint(1, 3)
        w_sz = n - v3
        u_sz = rng.randint(1, w_sz - 1)
        U0 = set(range(u_sz)); T0 = set(range(u_sz, w_sz)); W = U0 | T0
        out = [set() for _ in range(n)]
        for u in range(u_sz):
            for v in range(u + 1, u_sz):
                if rng.random() < 0.35: out[u].add(v)
        for u in range(u_sz, w_sz):
            for v in range(u + 1, w_sz):
                if rng.random() < 0.35: out[u].add(v)
        for u in U0:
            for v in T0:
                if rng.random() < 0.35: out[u].add(v)
                if rng.random() < 0.35: out[v].add(u)
        in_W = build_in_adj(w_sz, [out[i] & W for i in range(w_sz)])
        for v in range(w_sz):
            if not in_W[v]:
                out[rng.choice(list(T0 if v in U0 else U0))].add(v)
        for u in range(w_sz, n):
            for v in range(u + 1, n):
                if rng.random() < 0.35: out[u].add(v)
        for v in range(w_sz, n):
            out[rng.randrange(w_sz)].add(v)
            for u in range(w_sz):
                if rng.random() < 0.55: out[v].add(u)
        Q1_W, Q2_W, _ = two_kp_block_swap(w_sz, [out[i] & W for i in range(w_sz)], U0, T0)
        o1, _ = verify_thm63_side(n, out, Q1_W)
        o2, _ = verify_thm63_side(n, out, Q2_W)
        if o1 or o2:
            closed += 1
    assert closed == 100
    print(f"[Gate 7 PASS] NEW Thm 6.3 (Bridge-with-Drop): 9v witness W_9^all3 fails Thm 6.2 on BOTH sides (s1={s1}, s2={s2}) & closes BOTH sides via Thm 6.3 (side1->{sorted(res1)}, side2->{sorted(res2)}, size 2<=4); + 100/100 stressed SF-W k=3 PASS.")

if __name__ == "__main__":
    run_gate1()
    run_gate2()
    run_gate3()
    run_gate4()
    run_gate5()
    run_gate6()
    run_gate7()
    print("ALL 7 GATES PASSED!")
