#!/usr/bin/env python3
"""
Focused hunt:
  1) Attack (H2) All-Pairs Hull directly via SA on n=6..9 (both delete_Snew & keep_Snew,
     both standard & adversarial starve_x / dual-worst mu_R).
  2) Also hunt for a strictly oriented (H1) witness and a standard-mu_R (H1) witness.
"""
import random, math
from fractions import Fraction
from inspect_and_hunt_h1_h2 import (
    make_graph, get_A_S_U, nif_peel, all_qks_bitmask,
    solve_fsp_lp_float, solve_fsp_lp_exact, compute_profiles_exact
)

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

def get_adv_fsp_float(out_n, R_list, cost_fn=None):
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
        cov_rows.append([1.0 if ((c1 >> x) & 1) else 0.0 for x in range(k)])
        size_rows.append(float(sz))
        qsets.append({R_list[j] for j in range(k) if (qm >> j) & 1})
    obj = [0.0] * m if cost_fn is None else [float(cost_fn(qsets[i])) for i in range(m)]
    nc = k + 2
    n_sl = k + 1
    n_art = k + 1
    W = m + n_sl + n_art + 1
    tab = [[0.0] * W for _ in range(nc + 1)]
    for i in range(m):
        tab[0][i] = 1.0
    tab[0][m + n_sl + 0] = 1.0
    tab[0][W - 1] = 1.0
    for i in range(m):
        tab[1][i] = size_rows[i]
    tab[1][m + 0] = 1.0
    tab[1][W - 1] = k / 2.0
    for x in range(k):
        r = x + 2
        for i in range(m):
            tab[r][i] = cov_rows[i][x]
        tab[r][m + 1 + x] = -1.0
        tab[r][m + n_sl + 1 + x] = 1.0
        tab[r][W - 1] = 0.5
    basis = [m + n_sl + 0, m + 0] + [m + n_sl + 1 + x for x in range(k)]
    for r in [0] + list(range(2, nc)):
        for c in range(W):
            tab[nc][c] -= tab[r][c]
    for a_idx in range(n_art):
        tab[nc][m + n_sl + a_idx] = 0.0
    EPS = 1e-10
    def run_s(max_c):
        for _ in range(1500):
            enter = -1
            best_c = -EPS
            for c in range(max_c):
                if tab[nc][c] < best_c:
                    best_c = tab[nc][c]
                    enter = c
            if enter == -1:
                break
            leave = -1
            best_rat = 1e30
            for r in range(nc):
                a = tab[r][enter]
                if a > EPS:
                    rat = tab[r][W - 1] / a
                    if rat < best_rat - 1e-12 or (abs(rat - best_rat) <= 1e-12 and basis[r] < basis[leave]):
                        best_rat = rat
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
    run_s(W - 1)
    tab[nc] = [0.0] * W
    for i in range(m):
        tab[nc][i] = obj[i]
    for r in range(nc):
        b = basis[r]
        if b < m and abs(obj[b]) > 1e-15:
            fac = obj[b]
            for c in range(W):
                tab[nc][c] -= fac * tab[r][c]
    run_s(m + n_sl)
    alphas = [0.0] * m
    for r in range(nc):
        b = basis[r]
        if b < m:
            alphas[b] = max(0.0, tab[r][W - 1])
    s = sum(alphas)
    if s < 1e-9:
        return [(1.0, qsets[0])]
    return [(a / s, qsets[i]) for i, a in enumerate(alphas) if a > 1e-9]

def eval_profiles_float(n, out_n, in_n, lift_mode="delete_Snew", adv_cost_builder=None):
    profiles = []
    for v in range(n):
        Av, Sv, Uv = get_A_S_U(n, out_n, in_n, v)
        def get_mu(R, cur_v):
            R_list = sorted(R)
            if not R_list:
                return [(1.0, set())]
            cfn = None if adv_cost_builder is None else adv_cost_builder(cur_v)
            return get_adv_fsp_float(out_n, R_list, cfn)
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

def make_starve_builder(out_n, in_n, target_x, bloat_size=False):
    nx_in = in_n[target_x] | {target_x}
    def builder(cur_v):
        nv_in = in_n[cur_v]
        def cost(Q):
            c = 0.0
            if Q & nx_in:
                c += 2.0
            if target_x in out_n[cur_v] and not (Q & nv_in):
                c += 2.0
            if bloat_size:
                # Also push E|Q_R| UP to kill size slack!
                c -= 0.3 * len(Q)
            return c
        return cost
    return builder

def score_h1_h2(n, out_n, in_n, lift_mode="delete_Snew", bloat_size=True):
    min_sm, min_all, best_tx = 9.0, 9.0, 0
    for tx in range(n):
        profs = eval_profiles_float(n, out_n, in_n, lift_mode, make_starve_builder(out_n, in_n, tx, bloat_size))
        ok_all, t_all = solve_fsp_lp_float([p[0] for p in profs], [p[1] for p in profs], n)
        sm = [p for p in profs if p[1] <= n / 2.0 + 1e-9]
        ok_sm, t_sm = solve_fsp_lp_float([p[0] for p in sm], [p[1] for p in sm], n)
        ts = t_sm if ok_sm else -1.0
        ta = t_all if ok_all else -1.0
        if ts < min_sm:
            min_sm = ts; best_tx = tx
        if ta < min_all:
            min_all = ta
    return min_sm, min_all, best_tx

# 1) Hunt for strictly oriented H1 break (n=6, 7, 8)
print("=== Hunt 1: Strictly Oriented H1 Break (starve_x + bloat_size) ===")
for nn in (6, 7, 8):
    rng = random.Random(700 + nn)
    best = (9.0, 9.0, -1, None)
    for r in range(25):
        _, on, inn = random_sf_sinkfree(nn, rng.uniform(0.3, 0.75), rng, oriented=True)
        ts, ta, tx = score_h1_h2(nn, on, inn, "delete_Snew", True)
        cur = ts
        if cur < best[0]:
            best = (cur, ta, tx, [(u, v) for u in range(nn) for v in sorted(on[u])])
        if cur < 0.5 - 1e-6:
            break
        for step in range(60):
            u, v = rng.randrange(nn), rng.randrange(nn)
            if u == v:
                continue
            had = (v in on[u])
            rev = (u in on[v])
            if had:
                if len(on[u]) <= 1 or len(inn[v]) <= 1:
                    continue
                on[u].remove(v); inn[v].remove(u)
            elif rev:
                continue  # keep strictly oriented!
            else:
                on[u].add(v); inn[v].add(u)
            ts2, ta2, tx2 = score_h1_h2(nn, on, inn, "delete_Snew", True)
            if ts2 <= cur or rng.random() < math.exp((cur - ts2) / 0.03):
                cur = ts2
                if ts2 < best[0]:
                    best = (ts2, ta2, tx2, [(a, b) for a in range(nn) for b in sorted(on[a])])
                if ts2 < 0.5 - 1e-6:
                    break
            else:
                if had:
                    on[u].add(v); inn[v].add(u)
                else:
                    on[u].remove(v); inn[v].remove(u)
        if best[0] < 0.5 - 1e-6:
            break
    print(f"  Oriented n={nn}: H1_min={best[0]:.6f} (H2={best[1]:.6f}, tx={best[2]})")
    if best[0] < 0.5 - 1e-6:
        print(f"    ORIENTED H1 BREAK WITNESS: {best[3]}")

# 2) Hunt for H2 All-Pairs Break (n=6, 7, 8, 9; general & oriented; delete_Snew & keep_Snew)
print("\n=== Hunt 2: H2 All-Pairs Hull Break (starve_x + bloat_size) ===")
for lm in ("delete_Snew", "keep_Snew"):
    for nn in (6, 7, 8):
        rng = random.Random(900 + nn + (0 if lm == "delete_Snew" else 50))
        best = (9.0, 9.0, -1, None)
        for r in range(25):
            ori = (r % 2 == 0)
            _, on, inn = random_sf_sinkfree(nn, rng.uniform(0.2, 0.6), rng, oriented=ori)
            ts, ta, tx = score_h1_h2(nn, on, inn, lm, True)
            cur = ta
            if cur < best[0]:
                best = (cur, ts, tx, [(u, v) for u in range(nn) for v in sorted(on[u])])
            if cur < 0.5 - 1e-6:
                break
            for step in range(80):
                u, v = rng.randrange(nn), rng.randrange(nn)
                if u == v:
                    continue
                had = (v in on[u])
                if had:
                    if len(on[u]) <= 1 or len(inn[v]) <= 1:
                        continue
                    on[u].remove(v); inn[v].remove(u)
                else:
                    on[u].add(v); inn[v].add(u)
                ts2, ta2, tx2 = score_h1_h2(nn, on, inn, lm, True)
                if ta2 <= cur or rng.random() < math.exp((cur - ta2) / 0.03):
                    cur = ta2
                    if ta2 < best[0]:
                        best = (ta2, ts2, tx2, [(a, b) for a in range(nn) for b in sorted(on[a])])
                    if ta2 < 0.5 - 1e-6:
                        break
                else:
                    if had:
                        on[u].add(v); inn[v].add(u)
                    else:
                        on[u].remove(v); inn[v].remove(u)
            if best[0] < 0.5 - 1e-6:
                break
        status = "H2 BREAK!!" if best[0] < 0.5 - 1e-6 else "H2 survived"
        print(f"  [{lm:11s} | n={nn}] H2_min={best[0]:.6f} (H1={best[1]:.6f}, tx={best[2]}) -> {status}")
        if best[0] < 0.5 - 1e-6:
            print(f"    H2 BREAK WITNESS: {best[3]}")
