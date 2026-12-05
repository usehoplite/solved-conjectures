#!/usr/bin/env python3
"""
Ruthless hunter for (H1) small-only and (H2) all-pairs Theorem 1.2 convex-hull FSP
on sink-free SF digraphs, testing both delete_Snew (with valid W_bad_part) and keep_Snew,
with both standard and adversarial residual FSP distributions mu_R.
"""
import random
from fractions import Fraction

# ---------- Fast Float Simplex (1-phase from feasible BFS) ----------
def solve_fsp_lp_float(cov_rows, size_rows, n):
    m = len(cov_rows)
    if m == 0:
        return False, -1.0
    if min(size_rows) > n / 2.0 + 1e-12:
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
        inv_piv = 1.0 / piv
        for c in range(W):
            row_l[c] *= inv_piv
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
    if m == 0:
        return False, Fraction(-1), None, None, None
    half_n = Fraction(n, 2)
    k0 = min(range(m), key=lambda i: size_rows[i])
    if size_rows[k0] > half_n:
        return False, Fraction(-1), None, None, None
    others = [i for i in range(m) if i != k0]
    nv = len(others) + 1
    nc = n + 2
    W = nv + nc + 1
    Z = Fraction(0)
    ONE = Fraction(1)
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

def get_fsp_dist_on_induced(out_n, R_list):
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
    cov_rows = []
    size_rows = []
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
    m = len(qks)
    k0 = min(range(m), key=lambda i: size_rows[i])
    others = [i for i in range(m) if i != k0]
    nv = len(others) + 1
    nc = k + 2
    W = nv + nc + 1
    tab = [[0.0] * W for _ in range(nc + 1)]
    for j in range(len(others)):
        tab[0][j] = 1.0
    tab[0][nv + 0] = 1.0
    tab[0][W - 1] = 1.0
    for j, idx in enumerate(others):
        tab[1][j] = size_rows[idx] - size_rows[k0]
    tab[1][nv + 1] = 1.0
    tab[1][W - 1] = k / 2.0 - size_rows[k0]
    for x in range(k):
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
            break
        piv = tab[leave][enter]
        row_l = tab[leave]
        inv_piv = 1.0 / piv
        for c in range(W):
            row_l[c] *= inv_piv
        for r in range(nc + 1):
            if r == leave:
                continue
            fac = tab[r][enter]
            if abs(fac) > 1e-15:
                row_r = tab[r]
                for c in range(W):
                    row_r[c] -= fac * row_l[c]
        basis[leave] = enter
    alphas = [0.0] * m
    for r in range(nc):
        b = basis[r]
        if b < len(others):
            alphas[others[b]] = max(0.0, tab[r][W - 1])
    alphas[k0] = max(0.0, 1.0 - sum(alphas))
    s = sum(alphas)
    dist = []
    for i, a in enumerate(alphas):
        if a > 1e-9:
            qm = qks[i]
            qset = {R_list[j] for j in range(k) if (qm >> j) & 1}
            dist.append((a / s, qset))
    return dist

def compute_pair_lift_profiles(n, out_n, in_n, lift_mode="delete_Snew"):
    profiles = []
    mu_cache = {}
    def get_mu(R):
        key = tuple(sorted(R))
        if key not in mu_cache:
            mu_cache[key] = get_fsp_dist_on_induced(out_n, list(key))
        return mu_cache[key]

    for v in range(n):
        Av, Sv, Uv = get_A_S_U(n, out_n, in_n, v)
        if not Sv:
            R = set(range(n)) - Av
            mu_R = get_mu(R)
            cov = [0.0] * n
            esz = 0.0
            for prob, QR in mu_R:
                if QR & in_n[v]:
                    Q = QR
                else:
                    Q = QR | {v}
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
                if lift_mode == "delete_Snew":
                    B = Av | Sv | N_seed | S_new
                else:
                    B = Av | Sv | N_seed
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
                mu_R = get_mu(R)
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

def eval_hulls(n, out_n, in_n, lift_mode="delete_Snew"):
    profs = compute_pair_lift_profiles(n, out_n, in_n, lift_mode=lift_mode)
    cov_all = [p[0] for p in profs]
    sz_all = [p[1] for p in profs]
    ok_all, t_all = solve_fsp_lp_float(cov_all, sz_all, n)
    small = [p for p in profs if p[1] <= n / 2.0 + 1e-9]
    cov_sm = [p[0] for p in small]
    sz_sm = [p[1] for p in small]
    ok_sm, t_sm = solve_fsp_lp_float(cov_sm, sz_sm, n)
    return (ok_sm, t_sm), (ok_all, t_all)

def make_graph(n, arcs):
    out_n = [set() for _ in range(n)]
    in_n = [set() for _ in range(n)]
    for u, v in arcs:
        if u != v:
            out_n[u].add(v)
            in_n[v].add(u)
    return n, out_n, in_n

def random_sf_sinkfree(n, p, rng, oriented=False):
    out_n = [set() for _ in range(n)]
    in_n = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if oriented:
                r = rng.random()
                if r < p / 2:
                    out_n[i].add(j); in_n[j].add(i)
                elif r < p:
                    out_n[j].add(i); in_n[i].add(j)
            else:
                if rng.random() < p:
                    out_n[i].add(j); in_n[j].add(i)
                if rng.random() < p:
                    out_n[j].add(i); in_n[i].add(j)
    for i in range(n):
        if not in_n[i]:
            cands = [x for x in range(n) if x != i and (not oriented or x not in out_n[i])]
            if not cands:
                cands = [x for x in range(n) if x != i]
            j = rng.choice(cands)
            out_n[j].add(i); in_n[i].add(j)
        if not out_n[i]:
            cands = [x for x in range(n) if x != i and (not oriented or x not in in_n[i])]
            if not cands:
                cands = [x for x in range(n) if x != i]
            j = rng.choice(cands)
            out_n[i].add(j); in_n[j].add(i)
    return n, out_n, in_n

d9_arcs = [
    (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
    (1, 6), (4, 6), (6, 0),
    (1, 7), (4, 7), (7, 0),
    (1, 8), (4, 8), (8, 0),
]
n, out_n, in_n = make_graph(9, d9_arcs)
print("D_9 delete_Snew (H1_sm, H2_all):", eval_hulls(n, out_n, in_n, "delete_Snew"))
print("D_9 keep_Snew   (H1_sm, H2_all):", eval_hulls(n, out_n, in_n, "keep_Snew"))

rng = random.Random(258)
min_h1_del = (9.0, None)
min_h2_del = (9.0, None)
min_h1_keep = (9.0, None)
min_h2_keep = (9.0, None)
h1_del_fails = 0
h2_del_fails = 0
h1_keep_fails = 0
h2_keep_fails = 0

for trial in range(1500):
    nn = rng.randint(4, 9)
    ori = (trial % 2 == 0)
    p = rng.uniform(0.15, 0.55) if not ori else rng.uniform(0.25, 0.85)
    nn, on, inn = random_sf_sinkfree(nn, p, rng, oriented=ori)
    (ok1, t1), (ok2, t2) = eval_hulls(nn, on, inn, "delete_Snew")
    if not ok1 or t1 < 0.5 - 1e-7:
        h1_del_fails += 1
    if t1 < min_h1_del[0]:
        min_h1_del = (t1, (nn, [(u, v) for u in range(nn) for v in sorted(on[u])]))
    if not ok2 or t2 < 0.5 - 1e-7:
        h2_del_fails += 1
    if t2 < min_h2_del[0]:
        min_h2_del = (t2, (nn, [(u, v) for u in range(nn) for v in sorted(on[u])]))

    (ok1k, t1k), (ok2k, t2k) = eval_hulls(nn, on, inn, "keep_Snew")
    if not ok1k or t1k < 0.5 - 1e-7:
        h1_keep_fails += 1
    if t1k < min_h1_keep[0]:
        min_h1_keep = (t1k, (nn, [(u, v) for u in range(nn) for v in sorted(on[u])]))
    if not ok2k or t2k < 0.5 - 1e-7:
        h2_keep_fails += 1
    if t2k < min_h2_keep[0]:
        min_h2_keep = (t2k, (nn, [(u, v) for u in range(nn) for v in sorted(on[u])]))

print(f"\n1500 random sink-free SF digraphs (n=4..9):")
print(f"  delete_Snew: H1 fails={h1_del_fails} (min={min_h1_del[0]:.6f}), H2 fails={h2_del_fails} (min={min_h2_del[0]:.6f})")
print(f"  keep_Snew  : H1 fails={h1_keep_fails} (min={min_h1_keep[0]:.6f}), H2 fails={h2_keep_fails} (min={min_h2_keep[0]:.6f})")
if h1_del_fails > 0:
    print("  H1 delete_Snew worst witness:", min_h1_del[1])
if h2_del_fails > 0:
    print("  H2 delete_Snew worst witness:", min_h2_del[1])
if h1_keep_fails > 0:
    print("  H1 keep_Snew worst witness:", min_h1_keep[1])
if h2_keep_fails > 0:
    print("  H2 keep_Snew worst witness:", min_h2_keep[1])
