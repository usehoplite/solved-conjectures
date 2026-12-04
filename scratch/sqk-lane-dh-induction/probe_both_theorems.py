#!/usr/bin/env python3
from fractions import Fraction
import random
from probe_blocked_alpha2 import all_qks, closed_out, maximal_qk_covs, exact_fh_lp, is_alpha_le2, blocked_info
from test_h10_and_4col12 import build_true_h10, bipartite_1kernel

def solve_skew_game_bipartisan(k, out_sub):
    if k == 0: return {}
    if k == 1: return {0: Fraction(1)}
    nv = 1 + 2 * k
    nr = 1 + k
    T = [[Fraction(0) for _ in range(nv + 1)] for _ in range(nr + 1)]
    basis = [0] * nr
    for u in range(k):
        T[0][1 + u] = Fraction(1)
    T[0][nv] = Fraction(1)
    basis[0] = 1
    for y in range(k):
        r = 1 + y
        T[r][0] = Fraction(1)
        T[r][1 + k + y] = Fraction(1)
        for u in range(k):
            if u == y or ((out_sub[u] >> y) & 1):
                T[r][1 + u] = Fraction(-1)
        basis[r] = 1 + k + y
        c0 = T[r][1]
        if c0 != 0:
            for j in range(nv + 1):
                T[r][j] -= c0 * T[0][j]
    T[nr][0] = Fraction(-1)
    while True:
        enter = next((j for j in range(nv) if T[nr][j] < 0), -1)
        if enter == -1: break
        leave = -1
        best = None
        for r in range(nr):
            a = T[r][enter]
            if a > 0:
                rat = T[r][nv] / a
                if leave == -1 or rat < best or (rat == best and basis[r] < basis[leave]):
                    best = rat; leave = r
        piv = T[leave][enter]
        for j in range(nv + 1): T[leave][j] /= piv
        for r in range(nr + 1):
            if r == leave: continue
            f = T[r][enter]
            if f != 0:
                for j in range(nv + 1): T[r][j] -= f * T[leave][j]
        basis[leave] = enter
    sol = [Fraction(0)] * nv
    for r in range(nr): sol[basis[r]] = T[r][nv]
    return {u: sol[1 + u] for u in range(k) if sol[1 + u] > 0}

def king_project(k, out_sub, u):
    all_m = (1 << k) - 1
    cur = u
    while True:
        npp = out_sub[cur] | (1 << cur)
        tmp = out_sub[cur]
        while tmp:
            w = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            npp |= out_sub[w]
        rem = all_m & ~npp
        if rem == 0:
            return cur
        cur = (rem & -rem).bit_length() - 1

def thm5_mu_for_unblocked(n, out, x):
    all_m = (1 << n) - 1
    in_x = sum(1 << u for u in range(n) if (out[u] >> x) & 1)
    M_mask = all_m & ~(out[x] | in_x | (1 << x))
    if M_mask == 0:
        return {closed_out(out, 1 << x): Fraction(1)}
    verts = [v for v in range(n) if (M_mask >> v) & 1]
    k = len(verts)
    out_sub = [0] * k
    for i in range(k):
        for j in range(k):
            if (out[verts[i]] >> verts[j]) & 1:
                out_sub[i] |= (1 << j)
    p = solve_skew_game_bipartisan(k, out_sub)
    mu_x = {}
    for u_idx, prob in p.items():
        ku = verts[king_project(k, out_sub, u_idx)]
        cov = closed_out(out, (1 << x) | (1 << ku))
        mu_x[cov] = mu_x.get(cov, Fraction(0)) + prob
    return mu_x

def test_extend_thm5_on_blocked(n, out):
    bl = blocked_info(n, out)
    unblocked = [v for v in range(n) if bl[v] == 0]
    blocked = [v for v in range(n) if bl[v] != 0]
    if not blocked:
        return True, Fraction(1), "all_unblocked"

    fixed_mu = {y: thm5_mu_for_unblocked(n, out, y) for y in unblocked}
    max_covs, _ = maximal_qk_covs(n, out)
    dom = {x: [i for i, m in enumerate(max_covs) if (m >> x) & 1] for x in blocked}
    pairs = [(x, y) for x in range(n) for y in range(x + 1, n) if x in blocked or y in blocked]
    const_cov = {}
    for x, y in pairs:
        c = Fraction(0)
        if x in fixed_mu:
            c += sum(p for m, p in fixed_mu[x].items() if (m >> y) & 1)
        if y in fixed_mu:
            c += sum(p for m, p in fixed_mu[y].items() if (m >> x) & 1)
        const_cov[(x, y)] = c

    mu_col = {}
    nv = 1
    for x in blocked:
        for cid in dom[x]:
            mu_col[(x, cid)] = nv; nv += 1
    slack_col = {}
    for pair in pairs:
        slack_col[pair] = nv; nv += 1
    nb = len(blocked)
    nr = nb + len(pairs)
    T = [[Fraction(0) for _ in range(nv + 1)] for _ in range(nr + 1)]
    basis = [0] * nr
    b_idx = {x: i for i, x in enumerate(blocked)}
    for x in blocked:
        r = b_idx[x]
        for cid in dom[x]: T[r][mu_col[(x, cid)]] = Fraction(1)
        T[r][nv] = Fraction(1)
        basis[r] = mu_col[(x, dom[x][0])]
    for pid, (x, y) in enumerate(pairs):
        r = nb + pid
        T[r][0] = Fraction(1)
        T[r][slack_col[(x, y)]] = Fraction(1)
        T[r][nv] = const_cov[(x, y)]
        if x in b_idx:
            for cid in dom[x]:
                if (max_covs[cid] >> y) & 1:
                    T[r][mu_col[(x, cid)]] -= Fraction(1)
        if y in b_idx:
            for cid in dom[y]:
                if (max_covs[cid] >> x) & 1:
                    T[r][mu_col[(y, cid)]] -= Fraction(1)
        basis[r] = slack_col[(x, y)]
        for u in (x, y):
            if u in b_idx:
                bc = basis[b_idx[u]]
                cf = T[r][bc]
                if cf != 0:
                    for j in range(nv + 1):
                        T[r][j] -= cf * T[b_idx[u]][j]
    T[nr][0] = Fraction(-1)
    while True:
        enter = next((j for j in range(nv) if T[nr][j] < 0), -1)
        if enter == -1: break
        leave = -1; best = None
        for r in range(nr):
            a = T[r][enter]
            if a > 0:
                rat = T[r][nv] / a
                if leave == -1 or rat < best or (rat == best and basis[r] < basis[leave]):
                    best = rat; leave = r
        if leave == -1: break
        piv = T[leave][enter]
        for j in range(nv + 1): T[leave][j] /= piv
        for r in range(nr + 1):
            if r == leave: continue
            f = T[r][enter]
            if f != 0:
                for j in range(nv + 1): T[r][j] -= f * T[leave][j]
        basis[leave] = enter
    val = T[nr][nv]
    return (val >= 1), val, f"blocked={len(blocked)}/{n}"

def main():
    out_h10 = build_true_h10(random.Random(1))
    ok, val, info = test_extend_thm5_on_blocked(10, out_h10)
    print(f"H10* extend Thm5: ok={ok}, val={val} ({info})")

    rng = random.Random(2026)
    tot = 0; ok_cnt = 0; min_v = Fraction(999)
    for n in (6, 7, 8):
        for _ in range(300):
            out = [0] * n
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < 0.5: out[i] |= (1 << j)
                    else: out[j] |= (1 << i)
            for _ in range(n * 2):
                u, v = rng.randrange(n), rng.randrange(n)
                if u == v: continue
                hu, hv = (out[u] >> v) & 1, (out[v] >> u) & 1
                out[u] &= ~(1 << v); out[v] &= ~(1 << u)
                if not is_alpha_le2(n, out):
                    if hu: out[u] |= (1 << v)
                    if hv: out[v] |= (1 << u)
            in_m = [sum(1 << u for u in range(n) if (out[u] >> v) & 1) for v in range(n)]
            if any(in_m[v] == 0 for v in range(n)): continue
            if any(((out[w] >> v) & 1) and ((in_m[w] & ~in_m[v]) == 0) for w in range(n) for v in range(n)): continue
            bl = blocked_info(n, out)
            if not any(b != 0 for b in bl): continue
            tot += 1
            ok, val, info = test_extend_thm5_on_blocked(n, out)
            if ok: ok_cnt += 1
            if val < min_v: min_v = val
            if not ok:
                print(f"  FAIL on n={n}: val={val} ({info})")
            if tot >= 60: break
        if tot >= 60: break
    print(f"Random blocked sf indom-free alpha<=2: {ok_cnt}/{tot} extend Thm5, min_val={min_v}")

if __name__ == "__main__":
    main()
