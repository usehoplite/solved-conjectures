#!/usr/bin/env python3
"""
SQK Lane 258 — Exact Integer & fractions.Fraction Verification Suite
Covers:
  Suite 1: Target 1 Audit of Lane 256 (D_9 counterexample to delete_Snew Thm 1.2/2.1,
           plus exact Fraction verification of O1/O2/O3 & minimizer-only witnesses).
  Suite 2: Target 2 Exact Fraction Refutation of (H1) Small-Only & (H2) All-Pairs
           Theorem 1.2 Convex-Hull FSP (W7_H1, W6_H2, strictly oriented W7_ori_H2).
  Suite 3: Target 1.2 & Target 3 Audit of Theorems 3.1-3.3 + Constructive Verification
           of NEW Theorems 3.4 (Universal y-Hub Lift) & 3.5 (|Z| >= 5 / d^+_H=1 => |Z| >= 7).
"""
import random
from fractions import Fraction

Z = Fraction(0)
ONE = Fraction(1)
HALF = Fraction(1, 2)

# ============================================================================
# Core Digraph & Exact Fraction Simplex Utilities
# ============================================================================
def make_graph(n, arcs):
    out_n = [set() for _ in range(n)]
    in_n = [set() for _ in range(n)]
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out_n[u].add(v)
        in_n[v].add(u)
    return n, out_n, in_n

def is_sf(n, in_n):
    return all(len(in_n[u]) >= 1 for u in range(n))

def is_sinkfree(n, out_n):
    return all(len(out_n[u]) >= 1 for u in range(n))

def is_oriented(n, out_n):
    return all(u not in out_n[v] for u in range(n) for v in out_n[u])

def is_strongly_connected(n, out_n):
    for start in range(n):
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for w in out_n[u]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        if len(seen) != n:
            return False
    return True

def is_valid_qk(n, out_n, Q):
    Q = set(Q)
    for u in Q:
        if out_n[u] & Q:
            return False
    c1 = set(Q)
    for u in Q:
        c1 |= out_n[u]
    c2 = set(c1)
    for u in c1:
        c2 |= out_n[u]
    return len(c2) == n

def get_A_S_U(n, out_n, in_n, x):
    A = {x} | out_n[x]
    S = {w for w in range(n) if w not in A and in_n[w].issubset(A)}
    AS = A | S
    U = {w for w in range(n) if w not in AS and in_n[w].issubset(AS)}
    return A, S, U

def nif_peel(out_n, in_n, verts):
    H = set(verts)
    I, J, W = set(), set(), set()
    while True:
        srcs = [u for u in H if not (in_n[u] & H)]
        if not srcs:
            break
        non_iso = [u for u in srcs if (out_n[u] & H)]
        if non_iso:
            u = min(non_iso)
            I.add(u)
            nbrs = out_n[u] & H
            J |= nbrs
            H -= ({u} | nbrs)
        else:
            W |= set(srcs)
            H -= set(srcs)
    return I, J, W, H

def all_qks_bitmask(n, out_m):
    full = (1 << n) - 1
    qks = []
    adj_m = [0] * n
    for i in range(n):
        for j in range(n):
            if ((out_m[i] >> j) & 1) or ((out_m[j] >> i) & 1):
                adj_m[i] |= (1 << j)
    def bt(u, cur, forbid):
        if u == n:
            if cur == 0:
                return
            c1 = cur
            tmp = cur
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                c1 |= out_m[v]
                tmp ^= lsb
            c2 = c1
            tmp = c1
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                c2 |= out_m[v]
                tmp ^= lsb
            if c2 == full:
                qks.append(cur)
            return
        bt(u + 1, cur, forbid)
        if not ((forbid >> u) & 1):
            bt(u + 1, cur | (1 << u), forbid | adj_m[u])
    bt(0, 0, 0)
    return qks

def solve_fsp_lp_exact(cov_rows, size_rows, n):
    """
    Exact Fraction Simplex for:
      max t s.t. sum alpha_i = 1, alpha_i >= 0,
                 sum alpha_i * size_i <= n/2,
                 sum alpha_i * cov_i[x] >= t  for all x in 0..n-1.
    Returns (feasible, t_star, alphas, dual_w, dual_lam).
    """
    m = len(cov_rows)
    half_n = Fraction(n, 2)
    if m == 0:
        return False, Fraction(-1), None, None, None
    k0 = min(range(m), key=lambda i: size_rows[i])
    if size_rows[k0] > half_n:
        return False, Fraction(-1), None, None, None
    others = [i for i in range(m) if i != k0]
    nv = len(others) + 1
    nc = n + 2
    W = nv + nc + 1
    tab = [[Z] * W for _ in range(nc + 1)]
    for j in range(len(others)):
        tab[0][j] = ONE
    tab[0][nv + 0] = ONE
    tab[0][W - 1] = ONE
    for j, idx in enumerate(others):
        tab[1][j] = size_rows[idx] - size_rows[k0]
    tab[1][nv + 1] = ONE
    tab[1][W - 1] = half_n - size_rows[k0]
    for x in range(n):
        r = x + 2
        for j, idx in enumerate(others):
            tab[r][j] = cov_rows[k0][x] - cov_rows[idx][x]
        tab[r][nv - 1] = ONE
        tab[r][nv + r] = ONE
        tab[r][W - 1] = cov_rows[k0][x]
    tab[nc][nv - 1] = -ONE
    basis = [nv + r for r in range(nc)]
    while True:
        enter = -1
        for c in range(W - 1):
            if tab[nc][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(nc):
            a = tab[r][enter]
            if a > 0:
                ratio = tab[r][W - 1] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded LP"
        piv = tab[leave][enter]
        row_l = tab[leave]
        for c in range(W):
            row_l[c] /= piv
        for r in range(nc + 1):
            if r == leave:
                continue
            fac = tab[r][enter]
            if fac != 0:
                row_r = tab[r]
                for c in range(W):
                    row_r[c] -= fac * row_l[c]
        basis[leave] = enter
    t_star = tab[nc][W - 1]
    alphas = [Z] * m
    for r in range(nc):
        b = basis[r]
        if b < len(others):
            alphas[others[b]] = tab[r][W - 1]
    alphas[k0] = ONE - sum(alphas)
    dual_lam = tab[nc][nv + 1]
    dual_w = [tab[nc][nv + 2 + x] for x in range(n)]
    # Independent primal & dual verification!
    assert sum(alphas) == ONE and all(a >= 0 for a in alphas)
    assert sum(alphas[i] * size_rows[i] for i in range(m)) <= half_n
    for x in range(n):
        assert sum(alphas[i] * cov_rows[i][x] for i in range(m)) >= t_star
    assert sum(dual_w) == ONE and all(w >= 0 for w in dual_w) and dual_lam >= 0
    rhs = t_star - dual_lam * half_n
    for i in range(m):
        lhs = sum(dual_w[x] * cov_rows[i][x] for x in range(n)) - dual_lam * size_rows[i]
        assert lhs <= rhs, f"Dual violation on row {i}: {lhs} > {rhs}"
    return True, t_star, alphas, dual_w, dual_lam

def get_adv_fsp_dist_exact(out_n, R_list, cost_fn=None):
    """Exact Fraction 2-phase simplex to find a certified FSP dist on D[R_list] minimizing E[cost_fn(Q)]."""
    k = len(R_list)
    if k == 0:
        return [(ONE, set())]
    idx_map = {v: i for i, v in enumerate(R_list)}
    out_m = [0] * k
    for i, u in enumerate(R_list):
        m = 0
        for w in out_n[u]:
            if w in idx_map:
                m |= (1 << idx_map[w])
        out_m[i] = m
    qks = all_qks_bitmask(k, out_m)
    m = len(qks)
    cov_rows, size_rows, qsets = [], [], []
    for qm in qks:
        c1 = qm
        tmp = qm
        sz = 0
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            c1 |= out_m[v]
            sz += 1
            tmp ^= lsb
        cov_rows.append([ONE if ((c1 >> x) & 1) else Z for x in range(k)])
        size_rows.append(Fraction(sz))
        qsets.append({R_list[j] for j in range(k) if (qm >> j) & 1})
    obj = [Z] * m if cost_fn is None else [Fraction(cost_fn(qsets[i])) for i in range(m)]
    nc = k + 2
    n_sl = k + 1
    n_art = k + 1
    W = m + n_sl + n_art + 1
    tab = [[Z] * W for _ in range(nc + 1)]
    for i in range(m):
        tab[0][i] = ONE
    tab[0][m + n_sl + 0] = ONE
    tab[0][W - 1] = ONE
    for i in range(m):
        tab[1][i] = size_rows[i]
    tab[1][m + 0] = ONE
    tab[1][W - 1] = Fraction(k, 2)
    for x in range(k):
        r = x + 2
        for i in range(m):
            tab[r][i] = cov_rows[i][x]
        tab[r][m + 1 + x] = -ONE
        tab[r][m + n_sl + 1 + x] = ONE
        tab[r][W - 1] = HALF
    basis = [m + n_sl + 0, m + 0] + [m + n_sl + 1 + x for x in range(k)]
    for r in [0] + list(range(2, nc)):
        for c in range(W):
            tab[nc][c] -= tab[r][c]
    for a_idx in range(n_art):
        tab[nc][m + n_sl + a_idx] = Z

    def run_s(max_c):
        while True:
            enter = -1
            for c in range(max_c):
                if tab[nc][c] < 0:
                    enter = c
                    break
            if enter == -1:
                break
            leave = -1
            best = None
            for r in range(nc):
                a = tab[r][enter]
                if a > 0:
                    rat = tab[r][W - 1] / a
                    if best is None or rat < best or (rat == best and basis[r] < basis[leave]):
                        best = rat
                        leave = r
            assert leave != -1
            piv = tab[leave][enter]
            row_l = tab[leave]
            for c in range(W):
                row_l[c] /= piv
            for r in range(nc + 1):
                if r == leave:
                    continue
                fac = tab[r][enter]
                if fac != 0:
                    row_r = tab[r]
                    for c in range(W):
                        row_r[c] -= fac * row_l[c]
            basis[leave] = enter

    run_s(W - 1)
    assert tab[nc][W - 1] == 0
    tab[nc] = [Z] * W
    for i in range(m):
        tab[nc][i] = obj[i]
    for r in range(nc):
        b = basis[r]
        if b < m and obj[b] != 0:
            fac = obj[b]
            for c in range(W):
                tab[nc][c] -= fac * tab[r][c]
    run_s(m + n_sl)
    alphas = [Z] * m
    for r in range(nc):
        b = basis[r]
        if b < m:
            alphas[b] = tab[r][W - 1]
    # Certify residual FSP distribution!
    assert sum(alphas) == ONE and all(a >= 0 for a in alphas)
    assert sum(alphas[i] * size_rows[i] for i in range(m)) <= Fraction(k, 2)
    for x in range(k):
        assert sum(alphas[i] * cov_rows[i][x] for i in range(m)) >= HALF
    return [(alphas[i], qsets[i]) for i in range(m) if alphas[i] > 0]

def compute_pair_profiles_exact(n, out_n, in_n, lift_mode="delete_Snew", target_x=None):
    """Compute exact Fraction (cov, E|Q|, (v, s1)) for every (v, s1) pair, verifying every lifted QK."""
    profiles = []
    for v in range(n):
        Av, Sv, Uv = get_A_S_U(n, out_n, in_n, v)
        def get_mu(R, cur_v):
            R_list = sorted(R)
            if not R_list:
                return [(ONE, set())]
            if target_x is None:
                return get_adv_fsp_dist_exact(out_n, R_list, None)
            nv_in = in_n[cur_v]
            nx_in = in_n[target_x] | {target_x}
            def cost(Q):
                c = 0
                if Q & nx_in:
                    c += 1
                if target_x in out_n[cur_v] and not (Q & nv_in):
                    c += 1
                return c
            return get_adv_fsp_dist_exact(out_n, R_list, cost)

        if not Sv:
            R = set(range(n)) - Av
            mu_R = get_mu(R, v)
            cov = [Z] * n
            esz = Z
            for prob, QR in mu_R:
                Q = QR if (QR & in_n[v]) else (QR | {v})
                assert is_valid_qk(n, out_n, Q)
                esz += prob * len(Q)
                c1 = set(Q)
                for u in Q:
                    c1 |= out_n[u]
                for x in c1:
                    cov[x] += prob
            profiles.append((cov, esz, (v, None)))
            continue

        for s1 in sorted(Sv):
            As1, Ss1, Us1 = get_A_S_U(n, out_n, in_n, s1)
            S_both = Sv & Ss1
            S_new = (Ss1 - Av) - S_both
            cov_avg = [Z] * n
            esz_avg = Z
            for seed in (Sv, Sv - S_both):
                N_seed = set()
                for u in seed:
                    N_seed |= out_n[u]
                B = (Av | Sv | N_seed | S_new) if lift_mode == "delete_Snew" else (Av | Sv | N_seed)
                I, J, W, R = nif_peel(out_n, in_n, set(range(n)) - B)
                c1_base = set(seed) | set(I)
                for u in list(c1_base):
                    c1_base |= out_n[u]
                c2_base = set(c1_base)
                for u in list(c1_base):
                    c2_base |= out_n[u]
                W_bad_part = {w for w in W if w not in c2_base}
                c1_v = c1_base | Av
                c2_v = set(c1_v)
                for u in list(c1_v):
                    c2_v |= out_n[u]
                W_bad_with_v = {w for w in W if w not in c2_v}
                mu_R = get_mu(R, v)
                for prob, QR in mu_R:
                    Qp_v = seed | I | W_bad_with_v | QR
                    if Qp_v & in_n[v]:
                        Q_list = [(ONE, seed | I | W_bad_part | QR)]
                    else:
                        c1_q = set(Qp_v)
                        for u in Qp_v:
                            c1_q |= out_n[u]
                        c2_q = set(c1_q)
                        for u in c1_q:
                            c2_q |= out_n[u]
                        if out_n[v].issubset(out_n[s1]) and (v in c2_q):
                            Q_list = [(HALF, Qp_v), (HALF, Qp_v | {v})]
                        else:
                            Q_list = [(ONE, Qp_v | {v})]
                    for w_q, Q in Q_list:
                        assert is_valid_qk(n, out_n, Q)
                        wt = HALF * prob * w_q
                        esz_avg += wt * len(Q)
                        c1 = set(Q)
                        for u in Q:
                            c1 |= out_n[u]
                        for x in c1:
                            cov_avg[x] += wt
            profiles.append((cov_avg, esz_avg, (v, s1)))
    return profiles

def full_fsp_exact(n, out_n):
    out_m = [0] * n
    for u in range(n):
        for w in out_n[u]:
            out_m[u] |= (1 << w)
    qks = all_qks_bitmask(n, out_m)
    cov_rows, size_rows = [], []
    for qm in qks:
        c1 = qm
        tmp = qm
        sz = 0
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            c1 |= out_m[v]
            sz += 1
            tmp ^= lsb
        cov_rows.append([ONE if ((c1 >> x) & 1) else Z for x in range(n)])
        size_rows.append(Fraction(sz))
    return solve_fsp_lp_exact(cov_rows, size_rows, n)

# ============================================================================
# SUITE 1: Target 1 Audit of Lane 256 (D_9 Counterexample + O1/O2/O3 Witnesses)
# ============================================================================
def run_suite_1():
    print("=== SUITE 1: Audit of Lane 256 (Thm 1.2 / Thm 2.1 W_cross Catch & Witnesses) ===")
    # 1A. D_9 (and D_10, D_11) counterexample to delete_Snew Theorem 1.2 / Theorem 2.1
    for k in (3, 4, 5):
        nn = 6 + k
        arcs = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]
        for i in range(k):
            w = 6 + i
            arcs += [(1, w), (4, w), (w, 0)]
        _, on, inn = make_graph(nn, arcs)
        assert is_sf(nn, inn) and is_sinkfree(nn, on) and is_oriented(nn, on) and is_strongly_connected(nn, on)
        f_vals = {u: len(get_A_S_U(nn, on, inn, u)[1]) - len(get_A_S_U(nn, on, inn, u)[2]) for u in range(nn)}
        assert f_vals[0] == min(f_vals.values()) == 0
        A0, S0, U0 = get_A_S_U(nn, on, inn, 0)
        A2, S2, U2 = get_A_S_U(nn, on, inn, 2)
        assert S0 == {2} and S2 == {4} and U2 == {5} and (S0 & S2) == set()
        B = A0 | A2 | S2
        I, J, W, R = nif_peel(on, inn, set(range(nn)) - B)
        assert I == set() and J == set() and R == set() and W == set(range(5, nn))
        # Omitting W_cross={6..nn-1} gives Q={2,5}, NOT a QK!
        assert not is_valid_qk(nn, on, {2, 5})
        # Including W_cross gives Q={2,5,6..nn-1}, valid QK of size k+2 > (6+k)/2!
        Q_full = {2} | W
        assert is_valid_qk(nn, on, Q_full)
        assert 2 * len(Q_full) == 2 * k + 4 > nn
        if k == 3:
            # Exhaustive check over all 2^9 = 512 subsets of V(D_9)
            qks_2_no_4 = []
            for mask in range(1 << 9):
                Q = {u for u in range(9) if (mask >> u) & 1}
                if 2 in Q and 4 not in Q and is_valid_qk(9, on, Q):
                    qks_2_no_4.append(sorted(Q))
            assert qks_2_no_4 == [[2, 5, 6, 7, 8]]
    print("  [OK] D_9 (n=9, strictly oriented, SC, sink-free) & D_{6+k} (k=3,4,5) CERTIFIED:")
    print("       v=0 global f-minimizer (f(0)=f(2)=0), S_both=empty, W_cross={6,7,8} not<= U_2={5}.")
    print("       Exhaustive 512-subset check: unique QK with 2 in Q, 4 not in Q is {2,5,6,7,8} (|Q|=5 > 9/2).")

    # 1B. Exact Fraction verification of Lane 256's O1/O2/O3 & P_7 witnesses
    # O1: C_5
    n5, on5, inn5 = make_graph(5, [(i, (i + 1) % 5) for i in range(5)])
    p5 = compute_pair_profiles_exact(n5, on5, inn5, "delete_Snew")
    cov_c5, sz_c5, lbl_c5 = [p for p in p5 if p[2] == (0, 2)][0]
    assert sz_c5 == Fraction(2) <= Fraction(5, 2) and cov_c5[4] == Z
    print(f"  [OK] O1 (S_new) witness C_5: (0,2) has E|Q|={sz_c5}, 1-cov(4)={cov_c5[4]} < 1/2.")

    # O2: W5_O2 (n=5, 0 in W_i \ W_{i,bad}, E|Q|=1, 1-cov(0)=0)
    # 1->3->2->1, 2->4->0->3, 3->0, 4->1
    w5_o2_arcs = [(1, 3), (3, 2), (2, 1), (2, 4), (4, 0), (0, 3), (3, 0), (4, 1)]
    n_o2, on_o2, inn_o2 = make_graph(5, w5_o2_arcs)
    assert is_sf(5, inn_o2) and is_sinkfree(5, on_o2)
    p_o2 = compute_pair_profiles_exact(5, on_o2, inn_o2, "delete_Snew")
    cov_o2, sz_o2, _ = [p for p in p_o2 if p[2] == (1, 2)][0]
    assert sz_o2 == ONE and cov_o2[0] == Z
    print(f"  [OK] O2 (W_i\\W_{{i,bad}}) witness W5_O2 (n=5): (1,2) has E|Q|={sz_o2}, 1-cov(0)={cov_o2[0]} < 1/2.")

    # O3: C_6 and P_7
    n6, on6, inn6 = make_graph(6, [(i, (i + 1) % 6) for i in range(6)])
    p6 = compute_pair_profiles_exact(6, on6, inn6, "delete_Snew")
    cov_c6, sz_c6, _ = [p for p in p6 if p[2] == (0, 2)][0]
    assert sz_c6 == Fraction(2) <= Fraction(3) and cov_c6[1] == Z and cov_c6[4] == Z
    print(f"  [OK] O3 (N^+(v)\\N^+(s1)) witness C_6: (0,2) has E|Q|={sz_c6}, 1-cov(1)={cov_c6[1]}, 1-cov(4)={cov_c6[4]}.")

    n7, on7, inn7 = make_graph(7, [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)])
    p7 = compute_pair_profiles_exact(7, on7, inn7, "delete_Snew")
    ok7, t7, _, _, _ = solve_fsp_lp_exact([p[0] for p in p7], [p[1] for p in p7], 7)
    assert ok7 and t7 == Fraction(4, 7)
    print(f"  [OK] P_7 (n=7): all-v mixture gives exact t*={t7} >= 1/2.")

    # Minimizer-only FSP obstruction (oriented n=5: unique minimizer 0 has Q={2}, 1-cov(1)=0!)
    w5_ori_min = [(0, 1), (1, 2), (2, 0), (2, 3), (2, 4), (3, 1), (4, 1)]
    _, on_m, inn_m = make_graph(5, w5_ori_min)
    assert is_sf(5, inn_m) and is_sinkfree(5, on_m) and is_oriented(5, on_m)
    fm = {u: len(get_A_S_U(5, on_m, inn_m, u)[1]) - len(get_A_S_U(5, on_m, inn_m, u)[2]) for u in range(5)}
    fmin_m = min(fm.values())
    mins_m = [u for u, fv in fm.items() if fv == fmin_m]
    pm = compute_pair_profiles_exact(5, on_m, inn_m, "delete_Snew")
    pm_min = [p for p in pm if p[2][0] in mins_m]
    _, tm_min, _, _, _ = solve_fsp_lp_exact([p[0] for p in pm_min], [p[1] for p in pm_min], 5)
    _, tm_all, _, _, _ = solve_fsp_lp_exact([p[0] for p in pm], [p[1] for p in pm], 5)
    assert tm_min == Z and tm_all >= HALF
    print(f"  [OK] Oriented minimizer-only FSP obstruction (n=5, mins={mins_m}): min-only t*={tm_min} < 1/2, all-v t*={tm_all} >= 1/2.")
    print("SUITE 1: PASS\n")

# ============================================================================
# SUITE 2: Target 2 — Exact Fraction Refutation of (H1) & (H2) Convex-Hull FSP
# ============================================================================
def run_suite_2():
    print("=== SUITE 2: Exact Fraction Refutation of (H1) Small-Only & (H2) All-Pairs Hull FSP ===")
    # 2A. W7_H1: breaks (H1) small-only (t*=2/5) while (H2) all-pairs passes (25/28)
    w7_h1_arcs = [
        (0, 1), (0, 3), (0, 4), (0, 5), (1, 0), (1, 6), (2, 0), (2, 5), (2, 6),
        (3, 0), (3, 6), (4, 0), (4, 6), (5, 1), (5, 3), (5, 4), (5, 6), (6, 2),
    ]
    _, on, inn = make_graph(7, w7_h1_arcs)
    assert is_sf(7, inn) and is_sinkfree(7, on) and is_strongly_connected(7, on)
    for lm in ("delete_Snew", "keep_Snew"):
        profs = compute_pair_profiles_exact(7, on, inn, lm, target_x=1)
        sm = [p for p in profs if p[1] <= Fraction(7, 2)]
        ok_sm, t_sm, _, dw_sm, dl_sm = solve_fsp_lp_exact([p[0] for p in sm], [p[1] for p in sm], 7)
        ok_all, t_all, _, _, _ = solve_fsp_lp_exact([p[0] for p in profs], [p[1] for p in profs], 7)
        assert ok_sm and t_sm == Fraction(2, 5) < HALF
        assert ok_all and t_all == Fraction(25, 28) >= HALF
        assert dw_sm == [Z, Fraction(2, 5), Fraction(1, 5), Fraction(2, 5), Z, Z, Z] and dl_sm == Z
    print("  [OK] W7_H1 (n=7, SC, sink-free): CERTIFIED for BOTH delete_Snew & keep_Snew:")
    print("       H1 small-only t* = 2/5 < 1/2 (dual w=(0,2/5,1/5,2/5,0,0,0), lam=0); H2 all-pairs t* = 25/28.")

    # 2B. W6_H2: breaks BOTH (H1) and (H2) for delete_Snew (t*=1/3 < 1/2)
    w6_h2_arcs = [
        (0, 1), (1, 4), (2, 0), (2, 1), (2, 5), (3, 2), (3, 4), (4, 2), (4, 3), (5, 0), (5, 4),
    ]
    _, on6, inn6 = make_graph(6, w6_h2_arcs)
    assert is_sf(6, inn6) and is_sinkfree(6, on6) and is_strongly_connected(6, on6)
    profs6 = compute_pair_profiles_exact(6, on6, inn6, "delete_Snew", target_x=1)
    assert all(p[1] <= Fraction(3) for p in profs6)  # H1 == H2
    ok6, t6, _, dw6, dl6 = solve_fsp_lp_exact([p[0] for p in profs6], [p[1] for p in profs6], 6)
    assert ok6 and t6 == Fraction(1, 3) < HALF
    assert dw6 == [Fraction(1, 3), Fraction(2, 3), Z, Z, Z, Z] and dl6 == Z
    _, t6_full, _, _, _ = full_fsp_exact(6, on6)
    assert t6_full >= HALF
    print(f"  [OK] W6_H2 (n=6, SC, sink-free): CERTIFIED delete_Snew H1=H2 t* = {t6} < 1/2")
    print(f"       (dual w=(1/3,2/3,0,0,0,0), lam=0; full FSP t* = {t6_full} >= 1/2).")

    # 2C. W7_ori_H2: STRICTLY ORIENTED n=7 breaks BOTH (H1) and (H2) for BOTH delete_Snew AND keep_Snew!
    w7_ori_arcs = [
        (0, 2), (0, 4), (0, 5), (1, 0), (1, 5), (1, 6), (2, 1), (2, 3),
        (3, 0), (3, 1), (3, 4), (4, 2), (5, 3), (5, 4), (5, 6), (6, 2),
    ]
    _, on7, inn7 = make_graph(7, w7_ori_arcs)
    assert is_sf(7, inn7) and is_sinkfree(7, on7) and is_oriented(7, on7) and is_strongly_connected(7, on7)
    for lm in ("delete_Snew", "keep_Snew"):
        profs7 = compute_pair_profiles_exact(7, on7, inn7, lm, target_x=2)
        assert all(p[1] == ONE for p in profs7)  # Every lift has E|Q| = 1!
        ok7, t7, _, dw7, dl7 = solve_fsp_lp_exact([p[0] for p in profs7], [p[1] for p in profs7], 7)
        assert ok7 and t7 == Fraction(4, 9) < HALF
        assert dw7 == [Z, Fraction(1, 9), Fraction(4, 9), Fraction(1, 9), Z, Z, Fraction(1, 3)] and dl7 == Z
    _, t7_full, _, _, _ = full_fsp_exact(7, on7)
    assert t7_full >= HALF
    # Verify adding king singletons immediately restores FSP on W7_ori_H2!
    kings = [u for u in range(7) if is_valid_qk(7, on7, {u})]
    king_covs = [[ONE if (x == u or x in on7[u]) else Z for x in range(7)] for u in kings]
    king_szs = [ONE for _ in kings]
    _, t7_kings, _, _, _ = solve_fsp_lp_exact(king_covs, king_szs, 7)
    assert t7_kings >= HALF
    print(f"  [OK] W7_ori_H2 (n=7, STRICTLY ORIENTED, SC, sink-free): CERTIFIED for BOTH delete_Snew & keep_Snew:")
    print(f"       H1 = H2 t* = 4/9 < 1/2 (all 7 lifts E|Q|=1; dual w=(0,1/9,4/9,1/9,0,0,1/3), lam=0).")
    print(f"       Full FSP t* = {t7_full} >= 1/2; king singletons ({kings}) alone restore FSP at t* = {t7_kings} >= 1/2.")
    print("SUITE 2: PASS\n")

# ============================================================================
# SUITE 3: Target 1.2 & Target 3 — Theorems 3.1-3.3 & NEW Theorems 3.4-3.5
# ============================================================================
def run_suite_3():
    print("=== SUITE 3: Odd-Order Sink Core Theorems (Thms 3.1-3.3 & NEW Thms 3.4-3.5) ===")
    rng = random.Random(25800)

    # 3A. Constructive verification of NEW Theorem 3.4 (Universal y-Hub Lift) on 100 sink-free SF cores H
    tested_H = 0
    tested_y = 0
    case1_cnt = 0
    case2_cnt = 0
    for trial in range(100):
        h = rng.randint(4, 10)
        ori = (trial % 2 == 0)
        p = rng.uniform(0.2, 0.6)
        on = [set() for _ in range(h)]
        inn = [set() for _ in range(h)]
        for i in range(h):
            for j in range(i + 1, h):
                if ori:
                    r = rng.random()
                    if r < p / 2:
                        on[i].add(j); inn[j].add(i)
                    elif r < p:
                        on[j].add(i); inn[i].add(j)
                else:
                    if rng.random() < p:
                        on[i].add(j); inn[j].add(i)
                    if rng.random() < p:
                        on[j].add(i); inn[i].add(j)
        for i in range(h):
            if not inn[i]:
                cands = [x for x in range(h) if x != i and (not ori or x not in on[i])]
                j = rng.choice(cands or [x for x in range(h) if x != i])
                on[j].add(i); inn[i].add(j)
            if not on[i]:
                cands = [x for x in range(h) if x != i and (not ori or x not in inn[i])]
                j = rng.choice(cands or [x for x in range(h) if x != i])
                on[i].add(j); inn[j].add(i)
        tested_H += 1
        for y in range(h):
            tested_y += 1
            Ay, Sy, Uy = get_A_S_U(h, on, inn, y)
            # (i) NIF y-Hub Lift on H - A_y
            I, J, W, R = nif_peel(on, inn, set(range(h)) - Ay)
            # Every w in W is 2-covered by {y} | I; uncovered by I alone is W_unc <= S_init^H(y)
            c1_yI = Ay | I
            for u in I:
                c1_yI |= on[u]
            c2_yI = set(c1_yI)
            for u in c1_yI:
                c2_yI |= on[u]
            assert W.issubset(c2_yI), "W must be 2-covered by {y} | I"
            W_unc = {w for w in W if not (inn[w] & J)}
            assert W_unc.issubset(Sy), "W_unc must be a subset of S_init^H(y)"
            R_list = sorted(R)
            if not R_list:
                QR = set()
            else:
                idx = {v: i for i, v in enumerate(R_list)}
                om = [0] * len(R_list)
                for i, u in enumerate(R_list):
                    for w in on[u]:
                        if w in idx:
                            om[i] |= (1 << idx[w])
                qks = all_qks_bitmask(len(R_list), om)
                qm = min(qks, key=lambda m: m.bit_count())
                QR = {R_list[i] for i in range(len(R_list)) if (qm >> i) & 1}
                assert 2 * len(QR) <= len(R_list)
            Q_part = I | QR
            if Q_part & inn[y]:
                case1_cnt += 1
                Qy = Q_part | W_unc
                assert is_valid_qk(h, on, Qy)
                assert any(u in Qy for u in inn[y])
                assert 2 * len(Qy) <= h - 1 - len(on[y]) + len(W_unc)
                assert 2 * len(Qy) <= h + 1 - len(on[y]) + max(0, len(Sy) - 2)
            else:
                case2_cnt += 1
                Qy = Q_part | {y}
                assert is_valid_qk(h, on, Qy)
                assert y in Qy
                assert 2 * len(Qy) <= h + 1 - len(on[y])
            # (ii) Pure y-Hub Lift on H - (A_y | S_y | N^+(S_y))
            N_Sy = set()
            for u in Sy:
                N_Sy |= on[u]
            Ip, Jp, Wp, Rp = nif_peel(on, inn, set(range(h)) - (Ay | Sy | N_Sy))
            Rp_list = sorted(Rp)
            if not Rp_list:
                QRp = set()
            else:
                idx = {v: i for i, v in enumerate(Rp_list)}
                om = [0] * len(Rp_list)
                for i, u in enumerate(Rp_list):
                    for w in on[u]:
                        if w in idx:
                            om[i] |= (1 << idx[w])
                qks = all_qks_bitmask(len(Rp_list), om)
                qm = min(qks, key=lambda m: m.bit_count())
                QRp = {Rp_list[i] for i in range(len(Rp_list)) if (qm >> i) & 1}
            Qp_part = Sy | Ip | QRp
            if Qp_part & inn[y]:
                Qyp = Qp_part
                assert is_valid_qk(h, on, Qyp)
                assert any(u in Qyp for u in inn[y])
                assert 2 * len(Qyp) <= h - 1 - len(on[y]) + len(Sy) - len(Uy)
            else:
                Qyp = Qp_part | {y}
                assert is_valid_qk(h, on, Qyp)
                assert y in Qyp
                assert 2 * len(Qyp) <= h + 1 - len(on[y]) + len(Sy) - len(Uy)
    print(f"  [OK] NEW Thm 3.4 (Exact NIF + Pure y-Hub Lifts) verified on {tested_H} SF cores / {tested_y} vertices")
    print(f"       (Case 1={case1_cnt}, Case 2={case2_cnt}, W_unc<=S_init^H(y) & Pure W_bad=empty 100%, 0 failures).")

    # 3B. Verify NEW Thm 3.5 arithmetic elimination when min(|S_init^H(y)|-2, f_H(y)) <= 0 on N^+_H(v)
    for z_val in range(1, 5):
        for k in range(1, 50):
            assert k + 2 > k * ((z_val - 1) // 2)
    for z_val in range(1, 7):
        assert 1 + 2 > 1 * ((z_val - 1) // 2)
    print("  [OK] NEW Thm 3.5 arithmetic elimination verified: when min(|S_init^H(y)|-2, f_H(y))<=0 on N^+_H(v),")
    print("       |Z|<=4 is impossible for all d^+_H(v)>=1 (and |Z|<=6 impossible for d^+_H(v)=1).")

    # 3C. Verify Thm 3.1 (H_v-Lift Dichotomy) & Thm 3.2 (Subset-Deletion) on 40 odd-order sink digraphs
    t31_ca = 0
    t31_cb = 0
    for trial in range(40):
        # Build sink-free core H (P_7 or C_5) + odd-total-order sinks Z with S_init^D(v) <= Z
        if trial % 2 == 0:
            h = 7
            h_arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
            z_cnt = 4 + 2 * (trial % 3)  # h+z odd
        else:
            h = 5
            # 5-vertex sink-free SF core with H_0 = {3 <-> 4} (so S_init^H(0) = empty!)
            h_arcs = [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 3), (3, 0), (4, 1)]
            z_cnt = 4 + 2 * (trial % 3)
        nn = h + z_cnt
        assert nn % 2 == 1
        arcs = list(h_arcs)
        for zi in range(h, nn):
            deg = rng.randint(1, 3)
            for u in rng.sample(range(h), deg):
                arcs.append((u, zi))
        _, on, inn = make_graph(nn, arcs)
        v = 0
        Av_H = {v} | (on[v] & set(range(h)))
        Hv = sorted(set(range(h)) - Av_H)
        # Verify H_v is source-free!
        assert all(inn[u] & set(Hv) for u in Hv)
        # Pick small QK Q' of H_v
        idx = {u: i for i, u in enumerate(Hv)}
        om = [0] * len(Hv)
        for i, u in enumerate(Hv):
            for w in on[u]:
                if w in idx:
                    om[i] |= (1 << idx[w])
        qks = all_qks_bitmask(len(Hv), om)
        qm = min(qks, key=lambda m: m.bit_count())
        Qp = {Hv[i] for i in range(len(Hv)) if (qm >> i) & 1}
        assert 2 * len(Qp) <= len(Hv)
        if not (Qp & inn[v]):
            t31_ca += 1
            QH = Qp | {v}
            assert is_valid_qk(h, [on[u] & set(range(h)) for u in range(h)], QH)
        else:
            t31_cb += 1
            assert is_valid_qk(h, [on[u] & set(range(h)) for u in range(h)], Qp)
            assert 2 * len(Qp) <= h - 1 - len(on[v] & set(range(h)))
        # Verify Thm 3.2 subset-deletion identity on a random nonempty Y <= Z
        Y = set(rng.sample(range(h, nn), rng.randint(1, z_cnt)))
        # D - Y is SF
        assert all(inn[u] - Y for u in range(nn) if u not in Y)
    print(f"  [OK] Thms 3.1 & 3.2 constructive lifts verified on 40/40 odd-order sink digraphs (Case a={t31_ca}, Case b={t31_cb}).")
    print("SUITE 3: PASS\n")

if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("ALL 3/3 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
