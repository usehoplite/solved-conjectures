#!/usr/bin/env python3
"""Clean exact-Fraction inspection of the 7v H1 witness + focused SA hunt for H1 & H2 breaks."""
import random, math
from fractions import Fraction

# ---------- Core exact & float utilities (self-contained, no top-level runs) ----------
def make_graph(n, arcs):
    out_n = [set() for _ in range(n)]
    in_n = [set() for _ in range(n)]
    for u, v in arcs:
        if u != v:
            out_n[u].add(v)
            in_n[v].add(u)
    return n, out_n, in_n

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

def solve_fsp_lp_float(cov_rows, size_rows, n):
    m = len(cov_rows)
    if m == 0 or min(size_rows) > n / 2.0 + 1e-12:
        return False, -1.0
    k0 = min(range(m), key=lambda i: size_rows[i])
    others = [i for i in range(m) if i != k0]
    nv = len(others) + 1
    nc = n + 2
    W = nv + nc + 1
    tab = [[0.0] * W for _ in range(nc + 1)]
    for j in range(len(others)):
        tab[0][j] = 1.0
    tab[0][nv + 0] = 1.0
    tab[0][W - 1] = 1.0
    for j, idx in enumerate(others):
        tab[1][j] = size_rows[idx] - size_rows[k0]
    tab[1][nv + 1] = 1.0
    tab[1][W - 1] = n / 2.0 - size_rows[k0]
    for x in range(n):
        r = x + 2
        for j, idx in enumerate(others):
            tab[r][j] = cov_rows[k0][x] - cov_rows[idx][x]
        tab[r][nv - 1] = 1.0
        tab[r][nv + r] = 1.0
        tab[r][W - 1] = cov_rows[k0][x]
    tab[nc][nv - 1] = -1.0
    basis = [nv + r for r in range(nc)]
    EPS = 1e-11
    for _ in range(2000):
        enter = -1
        best_c = -EPS
        for c in range(W - 1):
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
                if ratio < best_ratio - 1e-13 or (abs(ratio - best_ratio) <= 1e-13 and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            return True, 1e9
        piv = tab[leave][enter]
        row_l = tab[leave]
        inv_p = 1.0 / piv
        for c in range(W):
            row_l[c] *= inv_p
        for r in range(nc + 1):
            if r == leave:
                continue
            fac = tab[r][enter]
            if abs(fac) > 1e-15:
                row_r = tab[r]
                for c in range(W):
                    row_r[c] -= fac * row_l[c]
        basis[leave] = enter
    return True, tab[nc][W - 1]

def solve_fsp_lp_exact(cov_rows, size_rows, n):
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
    Z, ONE = Fraction(0), Fraction(1)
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
        if leave == -1:
            raise RuntimeError("Unbounded LP")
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
    return True, t_star, alphas, dual_w, dual_lam

def get_adv_fsp_dist_exact(out_n, R_list, cost_fn=None):
    """Exact Fraction 2-phase simplex to find a valid FSP dist on D[R_list] minimizing E[cost_fn(Q)]."""
    k = len(R_list)
    if k == 0:
        return [(Fraction(1), set())]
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
    Z, ONE, HALF = Fraction(0), Fraction(1), Fraction(1, 2)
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
            if leave == -1:
                raise RuntimeError("Unbounded")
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
    assert tab[nc][W - 1] == 0, f"Phase 1 nonzero: {tab[nc][W - 1]}"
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
    assert sum(alphas) == ONE
    # Verify FSP!
    assert sum(alphas[i] * size_rows[i] for i in range(m)) <= Fraction(k, 2)
    for x in range(k):
        assert sum(alphas[i] * cov_rows[i][x] for i in range(m)) >= HALF
    return [(alphas[i], qsets[i]) for i in range(m) if alphas[i] > 0]

def compute_profiles_exact(n, out_n, in_n, lift_mode="keep_Snew", target_x=None):
    Z, ONE, HALF = Fraction(0), Fraction(1), Fraction(1, 2)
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
                        wt = HALF * prob * w_q
                        esz_avg += wt * len(Q)
                        c1 = set(Q)
                        for u in Q:
                            c1 |= out_n[u]
                        for x in c1:
                            cov_avg[x] += wt
            profiles.append((cov_avg, esz_avg, (v, s1)))
    return profiles

# Inspect the 7-vertex witness!
w7_arcs = [(0, 1), (0, 3), (0, 4), (0, 5), (1, 0), (1, 6), (2, 0), (2, 5), (2, 6), (3, 0), (3, 6), (4, 0), (4, 6), (5, 1), (5, 3), (5, 4), (5, 6), (6, 2)]
n, on, inn = make_graph(7, w7_arcs)
print("=== EXACT FRACTION INSPECTION OF 7v WITNESS W7_H1 ===")
for lm in ("keep_Snew", "delete_Snew"):
    profs = compute_profiles_exact(n, on, inn, lm, target_x=1)
    ok_all, t_all, _, dw_all, dl_all = solve_fsp_lp_exact([p[0] for p in profs], [p[1] for p in profs], n)
    sm = [p for p in profs if p[1] <= Fraction(n, 2)]
    ok_sm, t_sm, _, dw_sm, dl_sm = solve_fsp_lp_exact([p[0] for p in sm], [p[1] for p in sm], n)
    print(f"  mode={lm:11s} (tx=1): H1_sm t*={t_sm} (dual_w={dw_sm}, lam={dl_sm}) | H2_all t*={t_all}")
    if t_sm < Fraction(1, 2):
        for cov, esz, lbl in profs:
            tag = "SMALL" if esz <= Fraction(n, 2) else "LARGE"
            print(f"    {lbl} [{tag}] E|Q|={esz} cov={[str(c) for c in cov]}")
