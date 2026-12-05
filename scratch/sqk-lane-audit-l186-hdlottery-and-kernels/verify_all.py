#!/usr/bin/env python3
"""
SQK Lane 191 — Exact integer / fractions.Fraction verification suite.
Audits Lane 186 (Theorems 2.1-2.5, Corollary 2.3), verifies General HDLottery
theorems & exact counterexamples (D4, T4+(2->z), D10), and verifies Kernel-Bearing
digraph theorems & refutations (D_CL5, D14 = DMK(P7), DMK(H) JointStrongSim closure).
"""

from fractions import Fraction
import itertools
import random
import sys


# ---------------------------------------------------------------------------
# Core exact digraph utilities
# ---------------------------------------------------------------------------

def build_adj(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid arc {(u, v)}"
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    return out, inn


def is_strongly_connected(n, out, inn):
    full = (1 << n) - 1
    for adj in (out, inn):
        vis = 1
        q = 1
        while q:
            b = q & -q
            u = b.bit_length() - 1
            q ^= b
            nx = adj[u] & ~vis
            vis |= nx
            q |= nx
        if vis != full:
            return False
    return True


def is_source_free(n, inn):
    return all(inn[v] != 0 for v in range(n))


def is_semicomplete(n, out):
    for u in range(n):
        for v in range(u + 1, n):
            if not (((out[u] >> v) & 1) or ((out[v] >> u) & 1)):
                return False
    return True


def is_qk_mask(n, out, mask):
    if mask == 0:
        return False
    o1 = 0
    m = mask
    while m:
        b = m & -m
        u = b.bit_length() - 1
        m ^= b
        if out[u] & mask:
            return False
        o1 |= out[u]
    reach = mask | o1
    r = o1
    while r:
        b = r & -r
        u = b.bit_length() - 1
        r ^= b
        reach |= out[u]
    return reach == (1 << n) - 1


def find_all_qks(n, out, inn):
    full = (1 << n) - 1
    res = []

    def dfs(i, cur, forb, o1):
        if i == n:
            if cur == 0:
                return
            reach = cur | o1
            r = o1
            while r:
                b = r & -r
                u = b.bit_length() - 1
                r ^= b
                reach |= out[u]
            if reach == full:
                res.append((cur, o1))
            return
        dfs(i + 1, cur, forb, o1)
        if not ((forb >> i) & 1):
            dfs(i + 1, cur | (1 << i), forb | out[i] | inn[i] | (1 << i), o1 | out[i])

    dfs(0, 0, 0, 0)
    return res


def kings_of(n, out):
    return [v for v in range(n) if is_qk_mask(n, out, 1 << v)]


def verify_jss_dist(n, out, dist):
    """Verify dist = list of (qk_mask, Fraction prob) satisfies JointStrongSim."""
    total = sum(p for _, p in dist)
    assert total == Fraction(1), f"Prob sum {total} != 1"
    pr_in = [Fraction(0)] * n
    pr_cov = [Fraction(0)] * n
    for qm, p in dist:
        assert p >= 0
        if p == 0:
            continue
        assert is_qk_mask(n, out, qm), f"Mask {qm} is not a QK"
        o1 = 0
        m = qm
        while m:
            b = m & -m
            u = b.bit_length() - 1
            m ^= b
            o1 |= out[u]
        closed = qm | o1
        for v in range(n):
            if (qm >> v) & 1:
                pr_in[v] += p
            if (closed >> v) & 1:
                pr_cov[v] += p
    for v in range(n):
        assert pr_in[v] <= Fraction(1, 2), f"Pr[{v} in Q] = {pr_in[v]} > 1/2"
        assert pr_cov[v] >= Fraction(1, 2), f"Pr[{v} in N+[Q]] = {pr_cov[v]} < 1/2"
    return max(pr_in), min(pr_cov)


def verify_sim_dist(n, out, dist):
    """Verify Plain Sim: Pr[v in N+[Q]] >= 1/2 for all v (no upper bound on Pr[v in Q])."""
    assert sum(p for _, p in dist) == Fraction(1)
    pr_cov = [Fraction(0)] * n
    for qm, p in dist:
        assert p >= 0
        if p == 0:
            continue
        assert is_qk_mask(n, out, qm)
        o1 = 0
        m = qm
        while m:
            b = m & -m
            u = b.bit_length() - 1
            m ^= b
            o1 |= out[u]
        closed = qm | o1
        for v in range(n):
            if (closed >> v) & 1:
                pr_cov[v] += p
    for v in range(n):
        assert pr_cov[v] >= Fraction(1, 2), f"Sim fail at {v}: {pr_cov[v]}"
    return min(pr_cov)


def verify_hdlottery_dist(n, out, dist):
    """Verify HDLottery: Pr[v in Q] <= 1/2 and (1/2)Pr[v in Q] + Pr[v in N+(Q)] >= 1/2."""
    assert sum(p for _, p in dist) == Fraction(1)
    pr_in = [Fraction(0)] * n
    pr_open = [Fraction(0)] * n
    for qm, p in dist:
        assert p >= 0
        if p == 0:
            continue
        assert is_qk_mask(n, out, qm)
        o1 = 0
        m = qm
        while m:
            b = m & -m
            u = b.bit_length() - 1
            m ^= b
            o1 |= out[u]
        assert (qm & o1) == 0, "Independent set intersected its open out-neighborhood"
        for v in range(n):
            if (qm >> v) & 1:
                pr_in[v] += p
            if (o1 >> v) & 1:
                pr_open[v] += p
    hd_vals = []
    for v in range(n):
        assert pr_in[v] <= Fraction(1, 2), f"HD Pr[{v} in Q] = {pr_in[v]} > 1/2"
        hv = Fraction(1, 2) * pr_in[v] + pr_open[v]
        assert hv >= Fraction(1, 2), f"HD val at {v} = {hv} < 1/2"
        hd_vals.append(hv)
    return max(pr_in), min(hd_vals)


# ---------------------------------------------------------------------------
# Exact Fraction Simplex LP solver:
#   Maximize t subject to A p >= t * 1, sum(p) = 1, p >= 0.
#   Returns (t_opt, p_opt) as exact Fractions.
# ---------------------------------------------------------------------------

def exact_maximin_lp(A):
    """
    Solve max t s.t. sum_j A[i][j] p_j - t >= 0 (i=0..m-1), sum_j p_j = 1, p_j >= 0.
    Assumes A[i][j] >= 0 (if all entries >= 0, t_opt >= 0).
    Uses exact Fraction two-phase simplex on:
      min (-t) s.t.
        -sum_j A[i][j] p_j + t + s_i = 0  (Wait: better to transform y_j = p_j / t when t > 0!)
    Even simpler & completely general:
      Variables x = (p_0..p_{n-1}, t, s_0..s_{m-1}) >= 0 (since A >= 0 => t >= 0).
      Constraints:
        sum_j p_j = 1
        sum_j A[i][j] p_j - t - s_i = 0   for i = 0..m-1.
      Maximize t.
    """
    m = len(A)
    n = len(A[0])
    # Two-phase simplex with Bland's rule for guaranteed exact termination.
    # Columns: p_0..p_{n-1} (0..n-1), t (n), s_0..s_{m-1} (n+1..n+m),
    #          artificials a_0..a_m (n+m+1 .. n+2m+1).
    num_real = n + 1 + m
    num_art = m + 1
    ncols = num_real + num_art
    nrows = m + 1

    # Build rows:
    # Row 0: sum p_j + a_0 = 1
    # Row i+1 (i=0..m-1): sum A[i][j] p_j - t - s_i + a_{i+1} = 0  (or multiply by -1? No, RHS=0 >= 0!)
    T = [[Fraction(0)] * (ncols + 1) for _ in range(nrows + 1)]
    basis = []

    # Row 0
    for j in range(n):
        T[0][j] = Fraction(1)
    T[0][num_real] = Fraction(1)
    T[0][ncols] = Fraction(1)
    basis.append(num_real)

    # Rows 1..m
    for i in range(m):
        for j in range(n):
            T[i + 1][j] = Fraction(A[i][j])
        T[i + 1][n] = Fraction(-1)
        T[i + 1][n + 1 + i] = Fraction(-1)
        T[i + 1][num_real + 1 + i] = Fraction(1)
        T[i + 1][ncols] = Fraction(0)
        basis.append(num_real + 1 + i)

    def pivot(r, c):
        piv = T[r][c]
        row_r = T[r]
        for j in range(ncols + 1):
            row_r[j] /= piv
        for i in range(nrows + 1):
            if i == r:
                continue
            factor = T[i][c]
            if factor != 0:
                row_i = T[i]
                for j in range(ncols + 1):
                    row_i[j] -= factor * row_r[j]
        basis[r] = c

    def run_simplex(active_cols):
        while True:
            # Bland's rule: smallest index c with T[nrows][c] < 0
            enter = -1
            for c in range(active_cols):
                if T[nrows][c] < 0:
                    enter = c
                    break
            if enter == -1:
                return
            leave = -1
            best_ratio = None
            for r in range(nrows):
                a = T[r][enter]
                if a > 0:
                    ratio = T[r][ncols] / a
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                        best_ratio = ratio
                        leave = r
            assert leave != -1, "Unbounded LP"
            pivot(leave, enter)

    # Phase 1: minimize sum of artificials => objective row has +1 on artificials, then subtract all rows
    for k in range(num_art):
        T[nrows][num_real + k] = Fraction(1)
    for r in range(nrows):
        for j in range(ncols + 1):
            T[nrows][j] -= T[r][j]
    run_simplex(ncols)
    assert T[nrows][ncols] == 0, f"Phase 1 infeasible: {T[nrows][ncols]}"

    # Drive any remaining artificials out of basis
    for r in range(nrows):
        if basis[r] >= num_real:
            for c in range(num_real):
                if T[r][c] != 0:
                    pivot(r, c)
                    break

    # Phase 2: maximize t <=> minimize -t
    T[nrows] = [Fraction(0)] * (ncols + 1)
    T[nrows][n] = Fraction(-1)
    for r in range(nrows):
        c = basis[r]
        if c < num_real and T[nrows][c] != 0:
            factor = T[nrows][c]
            for j in range(ncols + 1):
                T[nrows][j] -= factor * T[r][j]
    run_simplex(num_real)

    sol = [Fraction(0)] * ncols
    for r in range(nrows):
        sol[basis[r]] = T[r][ncols]
    p_opt = sol[:n]
    t_opt = sol[n]
    return t_opt, p_opt


# ---------------------------------------------------------------------------
# Constructive exact Fraction algorithm for Theorem 2.1 (Half-Diagonal Semicomplete Lottery)
# ---------------------------------------------------------------------------

def construct_semicomplete_hdlottery(n, out, inn):
    """
    Construct exact Fraction p in Delta(Kings(S)) satisfying:
      p_i <= 1/2  and  (1/2) p_j + sum_{i in N-(j)} p_i >= 1/2  for all j.
    """
    assert n >= 2 and is_source_free(n, inn) and is_semicomplete(n, out)
    # Step 1: check for universal out-neighbor u
    full = (1 << n) - 1
    for u in range(n):
        if (out[u] | (1 << u)) == full:
            # Source-free => pick any in-neighbor v of u
            v = (inn[u] & -inn[u]).bit_length() - 1
            p = [Fraction(0)] * n
            p[u] = Fraction(1, 2)
            p[v] = Fraction(1, 2)
            return p
    # Step 2: solve the half-diagonal game M_{i,j} via exact rational simplex
    M = [[Fraction(0)] * n for _ in range(n)]
    for j in range(n):
        for i in range(n):
            if i == j:
                M[j][i] = Fraction(1, 2)
            elif (out[i] >> j) & 1:
                M[j][i] = Fraction(1)
    t_opt, p = exact_maximin_lp(M)
    assert t_opt >= Fraction(1, 2), f"Minimax {t_opt} < 1/2!"
    # Step 3: dominance shift off non-kings onto a vertex x not 2-reached by u
    kings = set(kings_of(n, out))
    while True:
        bad = [u for u in range(n) if p[u] > 0 and u not in kings]
        if not bad:
            break
        u = bad[0]
        reach = (1 << u) | out[u]
        r = out[u]
        while r:
            b = r & -r
            w = b.bit_length() - 1
            r ^= b
            reach |= out[w]
        unreached = full ^ reach
        x = (unreached & -unreached).bit_length() - 1
        p[x] += p[u]
        p[u] = Fraction(0)
    # Step 4: check p_i <= 1/2 (if any p_u > 1/2, u would be universal, already handled!)
    for u in range(n):
        assert p[u] <= Fraction(1, 2), f"Unexpected p[{u}] = {p[u]} > 1/2 for non-universal king!"
    return p


# ---------------------------------------------------------------------------
# Modular composition helper S[H_0, ..., H_{k-1}]
# ---------------------------------------------------------------------------

def modular_compose(k, outS, fibres):
    """
    fibres: list of (n_i, arcs_i) for i = 0..k-1.
    Returns (N, arcs, offsets).
    """
    offsets = []
    cur = 0
    for ni, _ in fibres:
        offsets.append(cur)
        cur += ni
    N = cur
    arcs = []
    for i, (ni, arcs_i) in enumerate(fibres):
        oi = offsets[i]
        for u, v in arcs_i:
            arcs.append((oi + u, oi + v))
    for i in range(k):
        for j in range(k):
            if i != j and ((outS[i] >> j) & 1):
                oi, ni = offsets[i], fibres[i][0]
                oj, nj = offsets[j], fibres[j][0]
                for u in range(ni):
                    for v in range(nj):
                        arcs.append((oi + u, oj + v))
    return N, arcs, offsets


def lift_hdlottery_composition(k, outS, distS, fibres, fibre_dists):
    """Construct exact product distribution on S[H_0, ..., H_{k-1}]."""
    N, arcs, offsets = modular_compose(k, outS, fibres)
    outD, innD = build_adj(N, arcs)
    prod_dist = {}
    for qS, pS in distS:
        if pS == 0:
            continue
        chosen_parts = [i for i in range(k) if (qS >> i) & 1]
        lists = [fibre_dists[i] for i in chosen_parts]
        for combo in itertools.product(*lists):
            mask = 0
            prob = pS
            for idx, (qi, pi) in enumerate(combo):
                i = chosen_parts[idx]
                mask |= (qi << offsets[i])
                prob *= pi
            if prob > 0:
                prod_dist[mask] = prod_dist.get(mask, Fraction(0)) + prob
    return N, outD, innD, list(prod_dist.items())


# ---------------------------------------------------------------------------
# SUITE 1: Independent Audit of Lane 186
# ---------------------------------------------------------------------------

def run_suite_1():
    print("=== Suite 1: Independent Audit of Lane 186 ===")
    rng = random.Random(191001)

    # 1.1 Theorem 2.1: Half-Diagonal Semicomplete Lottery
    # Explicit edge cases
    edge_cases = []
    # (a) k=2 digon
    edge_cases.append(("K2_digon", 2, [(0, 1), (1, 0)]))
    # (b) C3
    edge_cases.append(("C3", 3, [(0, 1), (1, 2), (2, 0)]))
    # (c) Universal king with digons (n=5)
    arcs_uk = [(0, 1), (0, 2), (0, 3), (0, 4), (4, 0), (1, 2), (2, 3), (3, 4), (1, 3), (1, 4), (2, 4)]
    edge_cases.append(("UnivKing5", 5, arcs_uk))
    # (d) Non-SC semicomplete (C3 -> K2_digon)
    arcs_nonsc = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)] + [(u, v) for u in range(3) for v in (3, 4)]
    edge_cases.append(("NonSC_C3_to_K2", 5, arcs_nonsc))
    # (e) Paley P7
    arcs_p7 = [(u, (u + d) % 7) for u in range(7) for d in (1, 2, 4)]
    edge_cases.append(("Paley_P7", 7, arcs_p7))

    for name, n, arcs in edge_cases:
        out, inn = build_adj(n, arcs)
        p = construct_semicomplete_hdlottery(n, out, inn)
        dist = [(1 << i, p[i]) for i in range(n) if p[i] > 0]
        mx_in, mn_hd = verify_hdlottery_dist(n, out, dist)
        if name == "Paley_P7":
            assert mx_in == Fraction(1, 7) and mn_hd == Fraction(1, 2)
    # 40 random arbitrary-digon source-free semicomplete digraphs (k=2..8)
    tested_sc = 0
    while tested_sc < 40:
        k = rng.randint(2, 8)
        arcs = []
        p_digon = rng.uniform(0.0, 0.7)
        for u in range(k):
            for v in range(u + 1, k):
                r = rng.random()
                if r < p_digon:
                    arcs.append((u, v))
                    arcs.append((v, u))
                elif rng.random() < 0.5:
                    arcs.append((u, v))
                else:
                    arcs.append((v, u))
        out, inn = build_adj(k, arcs)
        if not is_source_free(k, inn):
            continue
        p = construct_semicomplete_hdlottery(k, out, inn)
        dist = [(1 << i, p[i]) for i in range(k) if p[i] > 0]
        verify_hdlottery_dist(k, out, dist)
        tested_sc += 1
    print(f"  [PASS] Thm 2.1 Half-Diagonal Semicomplete Lottery: 5 edge cases + {tested_sc} arbitrary-digon instances (exact Fraction).")

    # 1.2 Theorem 2.2 & Corollary 2.3: Semicomplete Composition Closure + Source-Peeling for Sim
    # Define diverse fibres H_i (including sources, sinks, digons, disconnected, singletons, DAGs, P7)
    def sim_by_source_peeling(n, arcs):
        """Exact source-peeling for Sim on any DAG or source-bearing digraph whose core is known."""
        out, inn = build_adj(n, arcs)
        rem = (1 << n) - 1
        q = 0
        while rem:
            srcs = []
            for v in range(n):
                if (rem >> v) & 1:
                    if (inn[v] & rem) == 0:
                        srcs.append(v)
            assert srcs, "Not a DAG"
            for s in srcs:
                q |= (1 << s)
            to_del = 0
            for s in srcs:
                to_del |= (1 << s) | out[s]
            rem &= ~to_del
        return [(q, Fraction(1))]

    fibre_library = [
        ("K1", 1, [], [(1, Fraction(1))]),
        ("I3_empty", 3, [], [(0b111, Fraction(1))]),
        ("DAG_P4", 4, [(0, 1), (1, 2), (2, 3)], sim_by_source_peeling(4, [(0, 1), (1, 2), (2, 3)])),
        ("Src_into_C3", 4, [(0, 1), (1, 2), (2, 3), (3, 1)], [((1 << 0) | (1 << 2), Fraction(1))]),
        ("Disconn_K1_C3", 4, [(1, 2), (2, 3), (3, 1)],
         [((1 << 0) | (1 << 1), Fraction(1, 3)), ((1 << 0) | (1 << 2), Fraction(1, 3)), ((1 << 0) | (1 << 3), Fraction(1, 3))]),
        ("C3_plus_sink", 4, [(0, 1), (1, 2), (2, 0), (0, 3)],
         [(1 << 0, Fraction(1, 3)), ((1 << 1) | (1 << 3), Fraction(1, 3)), (1 << 2, Fraction(1, 3))]),
        ("P7", 7, arcs_p7, [(1 << i, Fraction(1, 7)) for i in range(7)]),
    ]
    for name, nf, af, df in fibre_library:
        of, _ = build_adj(nf, af)
        verify_sim_dist(nf, of, df)

    # Verify 20 semicomplete compositions (including extended semicomplete with digons, non-quasi-transitive!)
    # Explicit non-quasi-transitive extended semicomplete: K2_digon[I2, I2]
    outK2, innK2 = build_adj(2, [(0, 1), (1, 0)])
    pK2 = construct_semicomplete_hdlottery(2, outK2, innK2)
    distK2 = [(1 << i, pK2[i]) for i in range(2)]
    N_es, out_es, inn_es, dist_es = lift_hdlottery_composition(
        2, outK2, distK2,
        [(2, []), (2, [])],
        [[(0b11, Fraction(1))], [(0b11, Fraction(1))]]
    )
    verify_jss_dist(N_es, out_es, dist_es)
    # Confirm K2_digon[I2, I2] is NOT quasi-transitive: 0 -> 2 -> 1 yet no arc between 0 and 1!
    assert ((out_es[0] >> 2) & 1) and ((out_es[2] >> 1) & 1) and not ((out_es[0] >> 1) & 1) and not ((out_es[1] >> 0) & 1)

    comp_count = 0
    for _ in range(20):
        # Pick a random source-free semicomplete quotient S (k=2..5)
        while True:
            k = rng.randint(2, 5)
            arcsS = []
            for u in range(k):
                for v in range(u + 1, k):
                    r = rng.random()
                    if r < 0.3:
                        arcsS += [(u, v), (v, u)]
                    elif r < 0.65:
                        arcsS.append((u, v))
                    else:
                        arcsS.append((v, u))
            outS, innS = build_adj(k, arcsS)
            if is_source_free(k, innS):
                break
        pS = construct_semicomplete_hdlottery(k, outS, innS)
        distS = [(1 << i, pS[i]) for i in range(k) if pS[i] > 0]
        chosen = [rng.choice(fibre_library) for _ in range(k)]
        fibres = [(c[1], c[2]) for c in chosen]
        fdists = [c[3] for c in chosen]
        N, outD, innD, distD = lift_hdlottery_composition(k, outS, distS, fibres, fdists)
        verify_jss_dist(N, outD, distD)
        comp_count += 1
    print(f"  [PASS] Thm 2.2 & Cor 2.3 Semicomplete Composition Closure: {comp_count} compositions + non-QT extended semicomplete K2[I2,I2] (exact Fraction).")

    # 1.3 Theorem 2.4: Kernel + Sub-Kernel Strong P & C3+K3
    # Verify 6-vertex SC C3 + K3 has 0 QKs disjoint from K, yet Strong P
    arcs_c3k3 = [(0, 1), (1, 2), (2, 0), (3, 0), (4, 1), (5, 2), (0, 3), (1, 4), (2, 5)]
    out_c3k3, inn_c3k3 = build_adj(6, arcs_c3k3)
    assert is_strongly_connected(6, out_c3k3, inn_c3k3)
    kmask_c3k3 = (1 << 3) | (1 << 4) | (1 << 5)
    qks_c3k3 = find_all_qks(6, out_c3k3, inn_c3k3)
    assert all((q & kmask_c3k3) != 0 for q, _ in qks_c3k3), "Expected 0 QKs disjoint from K in C3+K3"
    # Strong P pair: {0, 5} and {1, 3}
    q1 = (1 << 0) | (1 << 5)
    q2 = (1 << 1) | (1 << 3)
    assert (q1 & q2) == 0 and is_qk_mask(6, out_c3k3, q1) and is_qk_mask(6, out_c3k3, q2)
    verify_jss_dist(6, out_c3k3, [(q1, Fraction(1, 2)), (q2, Fraction(1, 2))])

    # Verify 20 random Kernel + Sub-Kernel instances satisfy Strong P via (K, K')
    ksk_ok = 0
    while ksk_ok < 20:
        ksz = rng.randint(1, 4)
        kpsz = rng.randint(1, 4)
        rsz = rng.randint(1, 4)
        n = ksz + kpsz + rsz
        # K = [0..ksz-1], K' = [ksz..ksz+kpsz-1], R = [ksz+kpsz..n-1]
        arcs = []
        # K out-kernel of D: every v in H = K' U R has in-neighbor in K
        for v in range(ksz, n):
            arcs.append((rng.randrange(ksz), v))
        # K' out-kernel of H: every v in R has in-neighbor in K'
        for v in range(ksz + kpsz, n):
            arcs.append((rng.randrange(ksz, ksz + kpsz), v))
        # Source-free: every k in K has in-neighbor in H
        for k in range(ksz):
            arcs.append((rng.randrange(ksz, n), k))
        # Random extra arcs preserving K indep and K' indep
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if u < ksz and v < ksz:
                    continue
                if ksz <= u < ksz + kpsz and ksz <= v < ksz + kpsz:
                    continue
                if rng.random() < 0.25:
                    arcs.append((u, v))
        arcs = list(set(arcs))
        out, inn = build_adj(n, arcs)
        Kmask = sum(1 << u for u in range(ksz))
        KPmask = sum(1 << u for u in range(ksz, ksz + kpsz))
        assert (Kmask & KPmask) == 0
        verify_jss_dist(n, out, [(Kmask, Fraction(1, 2)), (KPmask, Fraction(1, 2))])
        ksk_ok += 1
    print(f"  [PASS] Thm 2.4 Kernel + Sub-Kernel Strong P ({ksk_ok} certs) & 6v SC C3+K3 (0 QKs disjoint from K, Strong P).")

    # 1.4 Theorem 2.5: 3-OKP 6-Perm Backward-Lift Refutation on P7 (exact Farkas minimax = 1/3 < 1/2)
    out7, inn7 = build_adj(7, arcs_p7)
    parts = [{0, 1, 2}, {3, 4, 5}, {6}]

    def acyclic_kernel(S):
        rem = set(S)
        ker = set()
        while rem:
            srcs = [v for v in rem if not any((out7[u] >> v) & 1 for u in rem if u != v)]
            assert srcs
            ker.update(srcs)
            to_del = set(srcs) | {v for s in srcs for v in rem if (out7[s] >> v) & 1}
            rem -= to_del
        return ker

    lift_masks = set()
    for perm in itertools.permutations([0, 1, 2]):
        Ka = acyclic_kernel(parts[perm[0]])
        npa = {v for u in Ka for v in range(7) if (out7[u] >> v) & 1}
        Kb = acyclic_kernel(parts[perm[1]] - npa)
        npab = npa | {v for u in Kb for v in range(7) if (out7[u] >> v) & 1}
        Kc = acyclic_kernel(parts[perm[2]] - npab)
        Bc = set(Kc)
        npc = {v for u in Bc for v in range(7) if (out7[u] >> v) & 1}
        Bb = Kb - npc
        npbc = npc | {v for u in Bb for v in range(7) if (out7[u] >> v) & 1}
        Ba = Ka - npbc
        Q = Ba | Bb | Bc
        qm = sum(1 << u for u in Q)
        assert is_qk_mask(7, out7, qm)
        lift_masks.add(qm)
    assert lift_masks == {1 << 2, 1 << 5, 1 << 6}, f"Unexpected lift QKs: {lift_masks}"
    # Exact Farkas dual for JointStrongSim on { {2}, {5}, {6} } in P7:
    # Closed out-neighborhoods:
    #   N+[{2}] = {2, 3, 4, 6} -> misses {0, 1, 5}
    #   N+[{5}] = {5, 6, 0, 2} -> misses {1, 3, 4}
    #   N+[{6}] = {6, 0, 1, 3} -> misses {2, 4, 5}
    # Notice vertices 1, 4, 5 are each covered by AT MOST ONE of the 3 QKs:
    #   1 in N+[{6}] only; 4 in N+[{2}] only; 5 in N+[{5}] only!
    # With dual weights y(1)=y(4)=y(5)=1/3 (on coverage rows), for EVERY Q in {{2},{5},{6}},
    #   sum_{v in {1,4,5}} (1/3) * 1[v in N+[Q]] = 1/3 < 1/2!
    # Exact LP check:
    qlist = sorted(lift_masks)
    A_p7 = []
    for v in range(7):
        # 1 - 1[v in Q]
        A_p7.append([Fraction(0 if (q >> v) & 1 else 1) for q in qlist])
        # 1[v in N+[Q]]
        A_p7.append([Fraction(1 if (((q | out7[q.bit_length() - 1]) >> v) & 1) else 0) for q in qlist])
    t_p7, _ = exact_maximin_lp(A_p7)
    assert t_p7 == Fraction(1, 3), f"Expected 1/3, got {t_p7}"
    # Direct Farkas dual verification on {1, 4, 5}
    for q in qlist:
        u = q.bit_length() - 1
        cov = q | out7[u]
        dual_val = sum(Fraction(1, 3) for v in (1, 4, 5) if (cov >> v) & 1)
        assert dual_val == Fraction(1, 3)
    print(f"  [PASS] Thm 2.5 P7 3-OKP 6-perm backward-lift: distinct QKs = {{2}}, {{5}}, {{6}}; exact Farkas minimax = {t_p7} < 1/2.")


# ---------------------------------------------------------------------------
# SUITE 2: General HDLottery Theory, Modular Composition, and Exact Refutations
# ---------------------------------------------------------------------------

def run_suite_2():
    print("\n=== Suite 2: General HDLottery Theory & Exact Refutations ===")

    # 2.1 Open-Strong-P => HDLottery & General HDLottery Modular Composition (Plain Sim fibres)
    # Test on C4 (Open-Strong-P), C5 (not Open-Strong-P, satisfies HDLottery with 3/5), C11(1,2,4) (17/22)
    arcs_c4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
    out_c4, _ = build_adj(4, arcs_c4)
    dist_c4 = [((1 << 0) | (1 << 2), Fraction(1, 2)), ((1 << 1) | (1 << 3), Fraction(1, 2))]
    verify_hdlottery_dist(4, out_c4, dist_c4)

    arcs_c5 = [(u, (u + 1) % 5) for u in range(5)]
    out_c5, _ = build_adj(5, arcs_c5)
    dist_c5 = [((1 << u) | (1 << ((u + 2) % 5)), Fraction(1, 5)) for u in range(5)]
    mx5, hd5 = verify_hdlottery_dist(5, out_c5, dist_c5)
    assert mx5 == Fraction(2, 5) and hd5 == Fraction(3, 5)

    # Compose C5 (non-semicomplete HDLottery quotient!) with source-bearing Plain-Sim fibres
    fibres_c5 = [
        (1, []),                                           # K1 (source!)
        (3, [(0, 1), (1, 2)]),                             # P3 DAG (source!)
        (4, [(0, 1), (1, 2), (2, 3), (3, 1)]),             # Source into C3
        (2, []),                                           # I2 (2 sources!)
        (3, [(0, 1), (1, 2), (2, 0)]),                     # C3
    ]
    fdists_c5 = [
        [(1, Fraction(1))],
        [((1 << 0) | (1 << 2), Fraction(1))],
        [((1 << 0) | (1 << 2), Fraction(1))],
        [(0b11, Fraction(1))],
        [(1 << 0, Fraction(1, 3)), (1 << 1, Fraction(1, 3)), (1 << 2, Fraction(1, 3))],
    ]
    N_m, out_m, _, dist_m = lift_hdlottery_composition(5, out_c5, dist_c5, fibres_c5, fdists_c5)
    verify_jss_dist(N_m, out_m, dist_m)

    # Verify Iterated HDLottery Closure: C4[C3, C3, C5, K2_digon] satisfies HDLottery!
    arcs_c3 = [(0, 1), (1, 2), (2, 0)]
    dist_c3 = [(1 << i, Fraction(1, 3)) for i in range(3)]
    arcs_k2 = [(0, 1), (1, 0)]
    dist_k2 = [(1 << 0, Fraction(1, 2)), (1 << 1, Fraction(1, 2))]
    N_it, out_it, _, dist_it = lift_hdlottery_composition(
        4, out_c4, dist_c4,
        [(3, arcs_c3), (3, arcs_c3), (5, arcs_c5), (2, arcs_k2)],
        [dist_c3, dist_c3, dist_c5, dist_k2]
    )
    mx_it, hd_it = verify_hdlottery_dist(N_it, out_it, dist_it)
    assert mx_it <= Fraction(1, 4) and hd_it >= Fraction(1, 2)
    print(f"  [PASS] General HDLottery Modular Composition (Plain Sim fibres, N={N_m}) & Iterated HDLottery Closure (N={N_it}, max_in={mx_it}, min_HD={hd_it}).")

    # 2.2 Exact Refutation of "Strong P => HDLottery" & Minimum SC Counterexample D4
    arcs_d4 = [(0, 1), (0, 3), (1, 2), (2, 0), (3, 1)]
    out_d4, inn_d4 = build_adj(4, arcs_d4)
    assert is_strongly_connected(4, out_d4, inn_d4)
    # Oriented check (no digons)
    for u, v in arcs_d4:
        assert not ((out_d4[v] >> u) & 1)
    qks_d4 = find_all_qks(4, out_d4, inn_d4)
    assert sorted(q for q, _ in qks_d4) == [1 << 0, 1 << 2, (1 << 2) | (1 << 3)]
    # Confirm Strong P holds via ({0}, {2, 3})
    verify_jss_dist(4, out_d4, [(1 << 0, Fraction(1, 2)), ((1 << 2) | (1 << 3), Fraction(1, 2))])
    # Confirm vertex 1 is in 0 QKs => Pr[2 in N+(Q)] = 0
    assert all(((q >> 1) & 1) == 0 for q, _ in qks_d4)
    assert all(((o1 >> 2) & 1) == 0 for _, o1 in qks_d4)
    # Exact Farkas dual for HDLottery(D4):
    # Row A: 1 - 1[2 in Q] (weight 1/3)
    # Row B: (1/2)*1[2 in Q] + 1[2 in N+(Q)] = (1/2)*1[2 in Q] (weight 2/3)
    # For EVERY Q in QK(D4): (1/3)*(1 - 1[2 in Q]) + (2/3)*(1/2)*1[2 in Q] = 1/3 < 1/2!
    for q, o1 in qks_d4:
        inq2 = Fraction(1 if (q >> 2) & 1 else 0)
        innp2 = Fraction(1 if (o1 >> 2) & 1 else 0)
        assert innp2 == 0
        dual = Fraction(1, 3) * (1 - inq2) + Fraction(2, 3) * (Fraction(1, 2) * inq2 + innp2)
        assert dual == Fraction(1, 3)
    # Also verify exact LP optimum = 1/3
    A_d4 = []
    for v in range(4):
        A_d4.append([Fraction(0 if (q >> v) & 1 else 1) for q, _ in qks_d4])
        A_d4.append([Fraction(1, 2) * (1 if (q >> v) & 1 else 0) + (1 if (o1 >> v) & 1 else 0) for q, o1 in qks_d4])
    t_d4, _ = exact_maximin_lp(A_d4)
    assert t_d4 == Fraction(1, 3)
    print(f"  [PASS] Minimum SC HDLottery CE D4 (n=4, oriented, SC, Strong P): exact Farkas minimax = {t_d4} < 1/2 (max HD under Pr<=1/2 is 1/4).")

    # 2.3 Exact Refutation of HDLottery Sink-Deletion Closure (T4 + (2 -> z), n=5) & D10 (n=10 oriented SC)
    arcs_t4 = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)]
    out_t4, inn_t4 = build_adj(4, arcs_t4)
    p_t4 = construct_semicomplete_hdlottery(4, out_t4, inn_t4)
    verify_hdlottery_dist(4, out_t4, [(1 << i, p_t4[i]) for i in range(4) if p_t4[i] > 0])

    arcs_t4z = arcs_t4 + [(2, 4)]
    out_t4z, inn_t4z = build_adj(5, arcs_t4z)
    qks_t4z = find_all_qks(5, out_t4z, inn_t4z)
    assert all(((q >> 2) & 1) == 0 for q, _ in qks_t4z)
    assert all(((o1 >> 4) & 1) == 0 for _, o1 in qks_t4z)
    for q, o1 in qks_t4z:
        inq4 = Fraction(1 if (q >> 4) & 1 else 0)
        assert Fraction(1, 3) * (1 - inq4) + Fraction(2, 3) * (Fraction(1, 2) * inq4) == Fraction(1, 3)
    print("  [PASS] HDLottery Sink-Deletion Refutation T4+(2->z) (n=5): T4 satisfies HDLottery, T4+(2->z) has exact Farkas minimax = 1/3 < 1/2.")

    # D10 = T5 + 5 private vertices z_u with u -> z_u -> (u+1)%5 (oriented, SC, no sinks, no digons)
    arcs_d10 = [(u, (u + d) % 5) for u in range(5) for d in (1, 2)]
    for u in range(5):
        arcs_d10.append((u, 5 + u))
        arcs_d10.append((5 + u, (u + 1) % 5))
    out_d10, inn_d10 = build_adj(10, arcs_d10)
    assert is_strongly_connected(10, out_d10, inn_d10)
    qks_d10 = find_all_qks(10, out_d10, inn_d10)
    # Exact Farkas dual on D10:
    # Weight 1/15 on each (1 - 1[z_u in Q]) (sum = 5/15 = 1/3)
    # Weight 2/15 on each ((1/2)*1[z_u in Q] + 1[z_u in N+(Q)]) (sum = 10/15 = 2/3)
    # For EVERY Q in QK(D10):
    #   sum_{u=0}^4 [ (1/15)*(1 - 1[z_u in Q]) + (2/15)*((1/2)*1[z_u in Q] + 1[u in Q]) ]
    #   = 5/15 + (2/15) * |Q cap T5| <= 5/15 + 2/15 = 7/15 < 1/2!
    max_dual_d10 = Fraction(0)
    for q, o1 in qks_d10:
        val = Fraction(0)
        for u in range(5):
            z = 5 + u
            inqz = Fraction(1 if (q >> z) & 1 else 0)
            innpz = Fraction(1 if (o1 >> z) & 1 else 0)
            val += Fraction(1, 15) * (1 - inqz) + Fraction(2, 15) * (Fraction(1, 2) * inqz + innpz)
        assert val <= Fraction(7, 15), f"D10 dual exceeded 7/15: {val}"
        if val > max_dual_d10:
            max_dual_d10 = val
    print(f"  [PASS] D10 (n=10, oriented, SC, T5+5 private vertices): exact Farkas upper bound = {max_dual_d10} <= 7/15 < 1/2 across all {len(qks_d10)} QKs.")

    # 2.4 Positive benchmarks: C11(1,2,4) and Cayley(Z21, {1,2,4,8,16,11})
    arcs_11 = [(u, (u + d) % 11) for u in range(11) for d in (1, 2, 4)]
    out_11, inn_11 = build_adj(11, arcs_11)
    qks_11 = find_all_qks(11, out_11, inn_11)
    # Pick a size-3 QK with |N+(Q)|=7 and average over all 11 cyclic shifts
    q0_11 = next(q for q, o1 in qks_11 if bin(q).count("1") == 3 and bin(o1).count("1") == 7)
    dist_11 = []
    for s in range(11):
        qm = 0
        for v in range(11):
            if (q0_11 >> v) & 1:
                qm |= (1 << ((v + s) % 11))
        dist_11.append((qm, Fraction(1, 11)))
    mx11, hd11 = verify_hdlottery_dist(11, out_11, dist_11)
    assert mx11 == Fraction(3, 11) and hd11 == Fraction(17, 22)

    S21 = (1, 2, 4, 8, 16, 11)
    arcs_21 = [(u, (u + d) % 21) for u in range(21) for d in S21]
    out_21, _ = build_adj(21, arcs_21)
    # Find a 2-vertex QK {0, a}
    a21 = next(a for a in range(1, 21) if is_qk_mask(21, out_21, 1 | (1 << a)))
    dist_21 = [((1 << s) | (1 << ((a21 + s) % 21)), Fraction(1, 21)) for s in range(21)]
    mx21, hd21 = verify_hdlottery_dist(21, out_21, dist_21)
    assert mx21 == Fraction(2, 21) and hd21 == Fraction(11, 21)
    print(f"  [PASS] Positive HDLottery benchmarks: C11(1,2,4) (min_HD={hd11}), Cayley(Z21,S21) (min_HD={hd21}).")


# ---------------------------------------------------------------------------
# SUITE 3: Kernel-Bearing Digraphs (CL-Repair Refutation, D14 Non-StrongP, DMK(H) Closure)
# ---------------------------------------------------------------------------

def run_suite_3():
    print("\n=== Suite 3: Kernel-Bearing Digraphs (CL-Repair, D14, DMK(H) Closure) ===")

    # 3.1 Chvatal-Lovasz Repair Refutation: D_CL5 (5v, oriented, SC)
    arcs_cl5 = [(0, 1), (1, 2), (2, 0), (3, 0), (4, 1), (4, 2), (2, 3), (0, 4)]
    out_cl5, inn_cl5 = build_adj(5, arcs_cl5)
    assert is_strongly_connected(5, out_cl5, inn_cl5)
    for u, v in arcs_cl5:
        assert not ((out_cl5[v] >> u) & 1)
    # K = {3, 4} is an out-kernel of D_CL5
    K_cl5 = (1 << 3) | (1 << 4)
    assert (out_cl5[3] & K_cl5) == 0 and (out_cl5[4] & K_cl5) == 0
    assert (K_cl5 | out_cl5[3] | out_cl5[4]) == (1 << 5) - 1
    # Q2 = {0} is a QK of H = D_CL5[{0,1,2}] = C3
    out_h3, _ = build_adj(3, [(0, 1), (1, 2), (2, 0)])
    assert is_qk_mask(3, out_h3, 1 << 0)
    # Uncovered K vertices from Q2 = {0} in D_CL5:
    reach_q2 = (1 << 0) | out_cl5[0]
    r = out_cl5[0]
    while r:
        b = r & -r
        u = b.bit_length() - 1
        r ^= b
        reach_q2 |= out_cl5[u]
    K_unc = K_cl5 & ~reach_q2
    assert K_unc == (1 << 3), f"Expected K_unc={{3}}, got {K_unc}"
    # CL repair: Q' = K_unc U (Q2 \ N+(K_unc)) = {3}
    Q_prime = K_unc | ((1 << 0) & ~out_cl5[3])
    assert Q_prime == (1 << 3)
    assert not is_qk_mask(5, out_cl5, Q_prime), "Q' = {3} should NOT be a QK of D_CL5!"
    print("  [PASS] Chvatal-Lovasz Repair Refutation D_CL5 (n=5, oriented, SC): Q'={3} fails to 2-reach vertex 2.")

    # 3.2 Exact Refutation of "Kernel-Bearing SC => Strong P": D14 = DMK(P7)
    arcs_p7 = [(u, (u + d) % 7) for u in range(7) for d in (1, 2, 4)]
    arcs_d14 = list(arcs_p7)
    for u in range(7):
        arcs_d14.append((u, 7 + u))
        arcs_d14.append((7 + u, u))
    out_d14, inn_d14 = build_adj(14, arcs_d14)
    assert is_strongly_connected(14, out_d14, inn_d14)
    K_d14 = sum(1 << (7 + u) for u in range(7))
    # Confirm K_d14 is an out-kernel of D14
    k_cov = K_d14
    for u in range(7):
        assert (out_d14[7 + u] & K_d14) == 0
        k_cov |= out_d14[7 + u]
    assert k_cov == (1 << 14) - 1
    # Enumerate all QKs of D14
    qks_d14 = find_all_qks(14, out_d14, inn_d14)
    assert len(qks_d14) == 57
    # Confirm ZERO pairs of disjoint QKs (hence FAILS Strong P!)
    for i in range(len(qks_d14)):
        for j in range(i + 1, len(qks_d14)):
            assert (qks_d14[i][0] & qks_d14[j][0]) != 0, "Unexpected disjoint QK pair in D14!"
    # Yet D14 satisfies JointStrongSim via uniform distribution on 7 minimal QKs!
    dist_d14 = []
    for u in range(7):
        qm = 1 << u
        for j in range(7):
            if (inn_d14[u] >> j) & 1:
                qm |= (1 << (7 + j))
        dist_d14.append((qm, Fraction(1, 7)))
    mx14, mn14 = verify_jss_dist(14, out_d14, dist_d14)
    assert mx14 == Fraction(3, 7) and mn14 == Fraction(4, 7)
    print(f"  [PASS] D14 = DMK(P7) (n=14, SC, out-kernel K): {len(qks_d14)} QKs, 0 disjoint QK pairs (FAILS Strong P), JointStrongSim PASS (max_in={mx14}, min_cov={mn14}).")

    # 3.3 Digon-Matching Kernel Extension DMK(H) JointStrongSim Closure (Randomized E2-Lift on K)
    def build_and_verify_dmk(name, nH, arcsH, distH):
        outH, _ = build_adj(nH, arcsH)
        verify_jss_dist(nH, outH, distH)
        # Compute a_v, b_v, c_v
        a = [Fraction(0)] * nH
        b = [Fraction(0)] * nH
        for qm, p in distH:
            o1 = 0
            m = qm
            while m:
                bit = m & -m
                u = bit.bit_length() - 1
                m ^= bit
                o1 |= outH[u]
            for v in range(nH):
                if (qm >> v) & 1:
                    a[v] += p
                elif (o1 >> v) & 1:
                    b[v] += p
        theta = []
        for v in range(nH):
            c = Fraction(1) - a[v] - b[v]
            assert c <= Fraction(1, 2)
            if b[v] == 0:
                theta.append(Fraction(0))
            elif c + b[v] <= Fraction(1, 2):
                theta.append(Fraction(1))
            else:
                theta.append((Fraction(1, 2) - c) / b[v])
            assert Fraction(0) <= theta[-1] <= Fraction(1)
        # Build DMK(H)
        arcsD = list(arcsH) + [(v, nH + v) for v in range(nH)] + [(nH + v, v) for v in range(nH)]
        outD, _ = build_adj(2 * nH, arcsD)
        # Build exact lifted distribution (independent coin flips on E2 vertices)
        distD = {}
        for qm, p in distH:
            if p == 0:
                continue
            o1 = 0
            m = qm
            while m:
                bit = m & -m
                u = bit.bit_length() - 1
                m ^= bit
                o1 |= outH[u]
            base = qm
            e2_verts = []
            for v in range(nH):
                if (qm >> v) & 1:
                    continue
                elif (o1 >> v) & 1:
                    e2_verts.append(v)
                else:
                    base |= (1 << (nH + v))
            # Expand independent flips over e2_verts
            cur_list = [(base, p)]
            for v in e2_verts:
                th = theta[v]
                nxt = []
                for mask, pr in cur_list:
                    if th > 0:
                        nxt.append((mask | (1 << (nH + v)), pr * th))
                    if th < 1:
                        nxt.append((mask, pr * (Fraction(1) - th)))
                cur_list = nxt
            for mask, pr in cur_list:
                distD[mask] = distD.get(mask, Fraction(0)) + pr
        mx, mn = verify_jss_dist(2 * nH, outD, list(distD.items()))
        return mx, mn

    dmk_cases = [
        ("C3", 3, [(0, 1), (1, 2), (2, 0)], [(1 << i, Fraction(1, 3)) for i in range(3)]),
        ("T4", 4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)],
         [(1 << 0, Fraction(1, 2)), (1 << 3, Fraction(1, 2))]),
        ("D4", 4, [(0, 1), (0, 3), (1, 2), (2, 0), (3, 1)],
         [(1 << 0, Fraction(1, 2)), ((1 << 2) | (1 << 3), Fraction(1, 2))]),
        ("C5", 5, [(u, (u + 1) % 5) for u in range(5)],
         [((1 << u) | (1 << ((u + 2) % 5)), Fraction(1, 5)) for u in range(5)]),
        ("P7", 7, arcs_p7, [(1 << i, Fraction(1, 7)) for i in range(7)]),
    ]
    for name, nH, aH, dH in dmk_cases:
        mx, mn = build_and_verify_dmk(name, nH, aH, dH)
        assert mx <= Fraction(1, 2) and mn >= Fraction(1, 2)
    print(f"  [PASS] DMK(H) JointStrongSim Closure (Randomized E2-Lift on K): verified on {len(dmk_cases)} base digraphs (C3, T4, D4, C5, P7).")


def main():
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL 3 SUITES PASSED (100% exact integer/Fraction verification).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
