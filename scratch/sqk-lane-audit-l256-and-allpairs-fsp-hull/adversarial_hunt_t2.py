#!/usr/bin/env python3
"""
Adversarial hunter for (H1) small-only and (H2) all-pairs convex-hull FSP:
  1) Structured adversarial families (condensations, blowups, B_k, D_{6+k}, P_7 attachments, C5_star2_to2).
  2) Simulated Annealing / Hill-Climbing directly minimizing t_sm (H1) and t_all (H2) on n=5..10.
  3) Adversarial mu_R: for each R, pick a valid FSP distribution on R that MAXIMIZES
     Pr[Q_R cap N^-(v) != empty] (worst-case for Case 1 / O3!) or MINIMIZES coverage on target x*.
"""
import random
from fractions import Fraction
from hunt_allpairs_fsp import (
    solve_fsp_lp_float, solve_fsp_lp_exact, get_A_S_U, nif_peel,
    all_qks_bitmask, make_graph, random_sf_sinkfree
)

def get_adversarial_fsp_dist(out_n, R_list, bad_weights=None):
    """
    Find a valid FSP distribution mu_R on D[R_list] (E|Q_R| <= k/2, cov >= 1/2)
    that MINIMIZES sum_i alpha_i * bad_weights[i] (or maximizes -bad_weights).
    If bad_weights is None, minimizes E[|Q_R|] or picks an extreme FSP vertex.
    """
    k = len(R_list)
    if k == 0:
        return [(1.0, set())]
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
    cov_rows = []
    size_rows = []
    qsets = []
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
        cov_rows.append([1.0 if ((c1 >> x) & 1) else 0.0 for x in range(k)])
        size_rows.append(float(sz))
        qsets.append({R_list[j] for j in range(k) if (qm >> j) & 1})

    # First find ANY feasible FSP dist (or solve directly via 2-phase simplex to minimize obj)
    # Objective: minimize sum_i c_i * alpha_i subject to:
    #   sum_i alpha_i = 1
    #   sum_i size_i * alpha_i <= k/2
    #   sum_i cov_i[x] * alpha_i >= 1/2  for x in 0..k-1
    #   alpha_i >= 0
    if bad_weights is None:
        obj = [0.0] * m
    else:
        obj = [float(bad_weights(qsets[i])) for i in range(m)]

    # 2-phase simplex:
    # Constraints:
    # row 0: sum alpha_i + a0 = 1 (eq)
    # row 1: sum size_i alpha_i + s1 = k/2 (<=)
    # row 2..k+1: sum cov_i[x] alpha_i - s_{x+2} + a_{x+1} = 0.5 (>=)
    # Total vars: m (alpha) + (k+1) slacks + (k+1) artificials
    nc = k + 2
    n_sl = k + 1
    n_art = k + 1
    W = m + n_sl + n_art + 1
    tab = [[0.0] * W for _ in range(nc + 1)]
    # row 0
    for i in range(m):
        tab[0][i] = 1.0
    tab[0][m + n_sl + 0] = 1.0
    tab[0][W - 1] = 1.0
    # row 1
    for i in range(m):
        tab[1][i] = size_rows[i]
    tab[1][m + 0] = 1.0
    tab[1][W - 1] = k / 2.0
    # rows 2..k+1
    for x in range(k):
        r = x + 2
        for i in range(m):
            tab[r][i] = cov_rows[i][x]
        tab[r][m + 1 + x] = -1.0
        tab[r][m + n_sl + 1 + x] = 1.0
        tab[r][W - 1] = 0.5

    basis = [m + n_sl + 0, m + 0] + [m + n_sl + 1 + x for x in range(k)]
    # Phase 1: minimize sum of artificials
    for r in [0] + list(range(2, nc)):
        for c in range(W):
            tab[nc][c] -= tab[r][c]
    for a_idx in range(n_art):
        tab[nc][m + n_sl + a_idx] = 0.0

    EPS = 1e-10
    def run_simplex(max_col):
        for _ in range(2000):
            enter = -1
            best_c = -EPS
            for c in range(max_col):
                if tab[nc][c] < best_c:
                    best_c = tab[nc][c]
                    enter = c
            if enter == -1:
                break
            leave = -1
            best_ratio = 1e30
            for r in range(nc):
                a = tab[r][enter]
                if a > EPS:
                    ratio = tab[r][W - 1] / a
                    if ratio < best_ratio - 1e-12 or (abs(ratio - best_ratio) <= 1e-12 and basis[r] < basis[leave]):
                        best_ratio = ratio
                        leave = r
            if leave == -1:
                break
            piv = tab[leave][enter]
            inv_p = 1.0 / piv
            row_l = tab[leave]
            for c in range(W):
                row_l[c] *= inv_p
            for r in range(nc + 1):
                if r == leave:
                    continue
                fac = tab[r][enter]
                if abs(fac) > 1e-14:
                    row_r = tab[r]
                    for c in range(W):
                        row_r[c] -= fac * row_l[c]
            basis[leave] = enter

    run_simplex(W - 1)
    # Phase 2: minimize sum obj[i]*alpha_i
    tab[nc] = [0.0] * W
    for i in range(m):
        tab[nc][i] = obj[i]
    for r in range(nc):
        b = basis[r]
        if b < m and abs(obj[b]) > 1e-15:
            fac = obj[b]
            for c in range(W):
                tab[nc][c] -= fac * tab[r][c]
    run_simplex(m + n_sl)
    alphas = [0.0] * m
    for r in range(nc):
        b = basis[r]
        if b < m:
            alphas[b] = max(0.0, tab[r][W - 1])
    s = sum(alphas)
    if s < 1e-9:
        return [(1.0, qsets[0])]
    return [(a / s, qsets[i]) for i, a in enumerate(alphas) if a > 1e-9]

def compute_profiles_adv(n, out_n, in_n, lift_mode="delete_Snew", adv_mode="none", target_x=None):
    """
    adv_mode:
      'none': standard FSP dist on R (maximizing min coverage on R)
      'force_case1': on each R, choose FSP dist MAXIMIZING Pr[Q_R cap N^-(v) != empty]
      'starve_x': on each R, choose FSP dist MINIMIZING 1-cov of target_x (or hitting N^-(v) if target_x in N^+(v))
    """
    profiles = []
    cache = {}
    for v in range(n):
        Av, Sv, Uv = get_A_S_U(n, out_n, in_n, v)
        def get_mu(R, cur_v):
            R_list = sorted(R)
            if not R_list:
                return [(1.0, set())]
            if adv_mode == "none":
                key = ("none", tuple(R_list))
                if key not in cache:
                    cache[key] = get_adversarial_fsp_dist(out_n, R_list, None)
                return cache[key]
            elif adv_mode == "force_case1":
                # maximize Pr[Q_R cap N^-(cur_v) != empty] => minimize -1[Q_R cap N^-(cur_v) != empty]
                nv_in = in_n[cur_v]
                key = ("fc1", tuple(R_list), tuple(sorted(nv_in & R)))
                if key not in cache:
                    cache[key] = get_adversarial_fsp_dist(
                        out_n, R_list, lambda Q: -1.0 if (Q & nv_in) else 0.0
                    )
                return cache[key]
            elif adv_mode == "starve_x":
                # minimize Pr[target_x in N^+[Q_final]]
                # If target_x in N^+(cur_v): forcing Case 1 avoids adding cur_v!
                # Also avoid Q_R hitting N^-[target_x].
                nv_in = in_n[cur_v]
                nx_in = in_n[target_x] | {target_x}
                def cost(Q):
                    c = 0.0
                    if Q & nx_in:
                        c += 1.0
                    if target_x in out_n[cur_v] and not (Q & nv_in):
                        c += 1.0
                    return c
                return get_adversarial_fsp_dist(out_n, R_list, cost)

        if not Sv:
            R = set(range(n)) - Av
            mu_R = get_mu(R, v)
            cov = [0.0] * n
            esz = 0.0
            for prob, QR in mu_R:
                Q = QR if (QR & in_n[v]) else (QR | {v})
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
            cov_avg = [0.0] * n
            esz_avg = 0.0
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
                        Q_list = [(1.0, seed | I | W_bad_part | QR)]
                    else:
                        c1_q = set(Qp_v)
                        for u in Qp_v:
                            c1_q |= out_n[u]
                        c2_q = set(c1_q)
                        for u in c1_q:
                            c2_q |= out_n[u]
                        if out_n[v].issubset(out_n[s1]) and (v in c2_q):
                            Q_list = [(0.5, Qp_v), (0.5, Qp_v | {v})]
                        else:
                            Q_list = [(1.0, Qp_v | {v})]
                    for w_q, Q in Q_list:
                        wt = 0.5 * prob * w_q
                        esz_avg += wt * len(Q)
                        c1 = set(Q)
                        for u in Q:
                            c1 |= out_n[u]
                        for x in c1:
                            cov_avg[x] += wt
            profiles.append((cov_avg, esz_avg, (v, s1)))
    return profiles

def check_graph_all_modes(name, n, out_n, in_n):
    worst = {}
    for lm in ("delete_Snew", "keep_Snew"):
        for am in ("force_case1",):
            profs = compute_profiles_adv(n, out_n, in_n, lm, am)
            ok_all, t_all = solve_fsp_lp_float([p[0] for p in profs], [p[1] for p in profs], n)
            sm = [p for p in profs if p[1] <= n / 2.0 + 1e-9]
            ok_sm, t_sm = solve_fsp_lp_float([p[0] for p in sm], [p[1] for p in sm], n)
            worst[(lm, "fc1")] = (t_sm if ok_sm else -1.0, t_all if ok_all else -1.0)
        # Also test starve_x for every x in 0..n-1!
        min_sm_st = 9.0
        min_all_st = 9.0
        best_x = -1
        for tx in range(n):
            profs = compute_profiles_adv(n, out_n, in_n, lm, "starve_x", target_x=tx)
            ok_all, t_all = solve_fsp_lp_float([p[0] for p in profs], [p[1] for p in profs], n)
            sm = [p for p in profs if p[1] <= n / 2.0 + 1e-9]
            ok_sm, t_sm = solve_fsp_lp_float([p[0] for p in sm], [p[1] for p in sm], n)
            ts = t_sm if ok_sm else -1.0
            ta = t_all if ok_all else -1.0
            if ts < min_sm_st:
                min_sm_st = ts
                best_x = tx
            if ta < min_all_st:
                min_all_st = ta
        worst[(lm, "starve_x")] = (min_sm_st, min_all_st, best_x)
    return worst

# 1. Structured adversarial families
structured = []

# C_5, C_6, P_7
structured.append(("C5", 5, [(i, (i+1)%5) for i in range(5)]))
structured.append(("C6", 6, [(i, (i+1)%6) for i in range(6)]))
structured.append(("P7", 7, [(i, (i+d)%7) for i in range(7) for d in (1, 2, 4)]))

# B_k gadgets: 0->1, 1->2..k+1, (2..k+1)->0 (and 2..k+1 -> 1? No, sink-free!)
for k in (3, 4, 5):
    arcs = [(0, 1)] + [(1, 2+i) for i in range(k)] + [(2+i, 0) for i in range(k)]
    structured.append((f"B_{k}", k+2, arcs))

# D_9 and D_10
for k in (3, 4):
    arcs = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)] + [(1,6+i) for i in range(k)] + [(4,6+i) for i in range(k)] + [(6+i,0) for i in range(k)]
    structured.append((f"D_{6+k}", 6+k, arcs))

# Asymmetric condensations: C3 -> C5, C5 -> C3, C5 -> C5, P7 -> C3
def condensation(arcs1, n1, arcs2, n2, cross):
    a = list(arcs1) + [(u+n1, v+n1) for u, v in arcs2] + [(u, v+n1) for u, v in cross]
    return n1 + n2, a

c3 = [(0,1),(1,2),(2,0)]
c5 = [(0,1),(1,2),(2,3),(3,4),(4,0)]
p7 = [(i, (i+d)%7) for i in range(7) for d in (1, 2, 4)]

structured.append(("C3->C5_1arc", *condensation(c3, 3, c5, 5, [(0, 0)])))
structured.append(("C5->C3_1arc", *condensation(c5, 5, c3, 3, [(0, 0)])))
structured.append(("C5->C3_all", *condensation(c5, 5, c3, 3, [(u, v) for u in range(5) for v in range(3)])))
structured.append(("C5_star2_to2", 7, c5 + [(5, 6), (6, 5), (0, 5), (1, 5)]))  # test variant
structured.append(("P7->C3_1arc", *condensation(p7, 7, c3, 3, [(0, 0)])))
structured.append(("P7->C3_star", *condensation(p7, 7, c3, 3, [(u, 0) for u in range(7)])))

print("=== Structured Families (with Adversarial mu_R) ===")
for name, nn, arcs in structured:
    _, on, inn = make_graph(nn, arcs)
    w = check_graph_all_modes(name, nn, on, inn)
    d_fc = w[("delete_Snew", "fc1")]
    d_st = w[("delete_Snew", "starve_x")]
    k_fc = w[("keep_Snew", "fc1")]
    k_st = w[("keep_Snew", "starve_x")]
    flag = ""
    if min(d_fc[0], d_fc[1], d_st[0], d_st[1], k_fc[0], k_fc[1], k_st[0], k_st[1]) < 0.5 - 1e-6:
        flag = "  <=== BREAK!!"
    print(f"  {name:14s} (n={nn:2d}): del[fc1=({d_fc[0]:.3f},{d_fc[1]:.3f}) st=({d_st[0]:.3f},{d_st[1]:.3f})] keep[fc1=({k_fc[0]:.3f},{k_fc[1]:.3f}) st=({k_st[0]:.3f},{k_st[1]:.3f})]{flag}")

# 2. Simulated Annealing directly minimizing H1 (delete_Snew & keep_Snew) with force_case1 & starve_x!
print("\n=== Adversarial Random + Hill-Climb Hunt (n=5..9, starve_x mu_R) ===")
rng = random.Random(2026)
found_breaks = []
for trial in range(300):
    nn = rng.randint(5, 8)
    ori = (trial % 2 == 0)
    p = rng.uniform(0.18, 0.55)
    nn, on, inn = random_sf_sinkfree(nn, p, rng, oriented=ori)
    # Quick starve_x check on delete_Snew & keep_Snew
    for lm in ("delete_Snew", "keep_Snew"):
        for tx in range(nn):
            profs = compute_profiles_adv(nn, on, inn, lm, "starve_x", target_x=tx)
            ok_all, t_all = solve_fsp_lp_float([p[0] for p in profs], [p[1] for p in profs], nn)
            sm = [p for p in profs if p[1] <= nn / 2.0 + 1e-9]
            ok_sm, t_sm = solve_fsp_lp_float([p[0] for p in sm], [p[1] for p in sm], nn)
            if (not ok_sm or t_sm < 0.5 - 1e-6) or (not ok_all or t_all < 0.5 - 1e-6):
                arcs = [(u, v) for u in range(nn) for v in sorted(on[u])]
                found_breaks.append((lm, tx, t_sm if ok_sm else -1.0, t_all if ok_all else -1.0, nn, arcs))
                print(f"  !!! BREAK FOUND ({lm}, tx={tx}): H1={t_sm:.5f}, H2={t_all:.5f}, n={nn}, arcs={arcs}")
                break
        if len(found_breaks) >= 5:
            break
    if len(found_breaks) >= 5:
        break

print(f"Total adversarial starve_x breaks found in 300 graphs: {len(found_breaks)}")
