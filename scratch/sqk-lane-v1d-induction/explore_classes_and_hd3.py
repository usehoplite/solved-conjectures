#!/usr/bin/env python3
"""Explore counterexample minimality, Small-QK WLQK, broad classes, and Hd3_any on 2-level petals."""

import random

def from_masks(out_masks):
    n = len(out_masks)
    out = list(out_masks)
    inn = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                inn[v] |= (1 << u)
    return n, out, inn

def from_arcs(n, arcs):
    out = [0] * n
    for u, v in arcs:
        if u != v:
            out[u] |= (1 << v)
    return from_masks(out)

def is_source_free(n, inn):
    return all(inn[i] != 0 for i in range(n))

def is_oriented(n, out, inn):
    return all((out[i] & inn[i]) == 0 for i in range(n))

def is_sc(n, out, inn):
    all_m = (1 << n) - 1
    for adj in (out, inn):
        vis = 1
        q = 1
        while q:
            u = (q & -q).bit_length() - 1
            q &= q - 1
            nxt = adj[u] & ~vis
            vis |= nxt
            q |= nxt
        if vis != all_m:
            return False
    return True

def enumerate_qks(n, out, inn):
    reach1 = [(1 << i) | out[i] for i in range(n)]
    reach2 = [0] * n
    adj = [0] * n
    for i in range(n):
        r = reach1[i]
        o = out[i]
        while o:
            j = (o & -o).bit_length() - 1
            o &= o - 1
            r |= out[j]
        reach2[i] = r
        adj[i] = (1 << i) | out[i] | inn[i]
    all_m = (1 << n) - 1
    qks = []

    def dfs(v, cur, cov, avail):
        if cov == all_m:
            qks.append(cur)
        if v >= n:
            return
        rem = avail & (~((1 << v) - 1))
        if cov != all_m:
            mc = cov
            t = rem
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                mc |= reach2[u]
            if mc != all_m:
                return
        if not rem:
            return
        u = (rem & -rem).bit_length() - 1
        dfs(u + 1, cur | (1 << u), cov | reach2[u], avail & ~adj[u])
        dfs(u + 1, cur, cov, avail & ~(1 << u))

    dfs(0, 0, 0, all_m)
    return qks, reach1, reach2

def check_variants(n, out, inn):
    qks, reach1, _ = enumerate_qks(n, out, inn)
    cap = n // 2
    all_m = (1 << n) - 1
    small = [q for q in qks if q.bit_count() <= cap]
    dom1s = []
    outqs = []
    for q in small:
        d1 = 0
        t = q
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            d1 |= reach1[u]
        dom1s.append(d1)
        outqs.append(d1 & ~q)
    v1d_m = 0
    v1d_out_m = 0
    vavoid_m = 0
    for q, d1, oq in zip(small, dom1s, outqs):
        v1d_m |= d1
        v1d_out_m |= oq
        vavoid_m |= (~q & all_m)
    v1d_2_ok = True
    fail_pair = None
    for u in range(n):
        for v in range(u + 1, n):
            pm = (1 << u) | (1 << v)
            if not any((d1 & pm) == pm for d1 in dom1s):
                v1d_2_ok = False
                fail_pair = (u, v)
                break
        if not v1d_2_ok:
            break
    return {
        "min_qk": min(q.bit_count() for q in qks),
        "num_qks": len(qks),
        "num_small": len(small),
        "v1d": v1d_m == all_m,
        "v1d_out": v1d_out_m == all_m,
        "v1d_2": v1d_2_ok,
        "v1d_2_fail_pair": fail_pair,
        "vavoid": vavoid_m == all_m,
        "vavoid_fail": [v for v in range(n) if not ((vavoid_m >> v) & 1)],
        "v1d_out_fail": [v for v in range(n) if not ((v1d_out_m >> v) & 1)],
        "small": small,
        "dom1s": dom1s,
    }

def check_hd3(n, out, inn):
    qks, _, _ = enumerate_qks(n, out, inn)
    undir = [out[i] | inn[i] for i in range(n)]
    nb3 = [0] * n
    for i in range(n):
        d1 = undir[i]
        d2 = d1
        t = d1
        while t:
            j = (t & -t).bit_length() - 1; t &= t - 1
            d2 |= undir[j]
        d3 = d2
        t = d2
        while t:
            j = (t & -t).bit_length() - 1; t &= t - 1
            d3 |= undir[j]
        nb3[i] = d3 & ~(1 << i)

    def max_matching(q_mask):
        mr = [-1] * n
        vmq = ((1 << n) - 1) & ~q_mask
        def aug(u, vis):
            cand = nb3[u] & vmq & ~vis[0]
            while cand:
                v = (cand & -cand).bit_length() - 1; cand &= cand - 1
                vis[0] |= (1 << v)
                if mr[v] == -1 or aug(mr[v], vis):
                    mr[v] = u
                    return True
            return False
        m = 0
        qm = q_mask
        while qm:
            u = (qm & -qm).bit_length() - 1; qm &= qm - 1
            if aug(u, [0]):
                m += 1
        return m

    min_sz = min(q.bit_count() for q in qks)
    any_ok = False
    min_ok = False
    best_def = n
    best_min_def = n
    for q in qks:
        d = q.bit_count() - max_matching(q)
        if d < best_def:
            best_def = d
        if d == 0:
            any_ok = True
            if q.bit_count() == min_sz:
                min_ok = True
        if q.bit_count() == min_sz and d < best_min_def:
            best_min_def = d
    return {"min_qk": min_sz, "num_qks": len(qks), "hd3_any": any_ok, "hd3_anymin": min_ok,
            "best_def": best_def, "best_min_def": best_min_def}

def check_small_qk_wlqk(n, out, inn):
    try:
        from scipy.optimize import linprog
        import numpy as np
    except ImportError:
        return None
    res = check_variants(n, out, inn)
    small = res["small"]
    dom1s = res["dom1s"]
    m = len(small)
    c = np.zeros(m + 1)
    c[-1] = -1.0
    A_ub = np.zeros((n, m + 1))
    for v in range(n):
        for j in range(m):
            if (dom1s[j] >> v) & 1:
                A_ub[v, j] = -1.0
        A_ub[v, -1] = 1.0
    b_ub = np.zeros(n)
    A_eq = np.zeros((1, m + 1))
    A_eq[0, :m] = 1.0
    b_eq = np.array([1.0])
    bounds = [(0, None)] * m + [(0, 1)]
    lp = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    return float(lp.x[-1]) if lp.success else None

def main():
    print("=== 1. MINIMALITY OF COUNTEREXAMPLES ===")
    n, out, inn = from_masks([6, 8, 2, 1])
    r = check_variants(n, out, inn)
    print(f"V1D-Out n=4 SC ori: ori={is_oriented(n,out,inn)} sc={is_sc(n,out,inn)} res={ {k:r[k] for k in ['min_qk','v1d','v1d_out','v1d_out_fail']} }")
    print("  Small-QK WLQK val:", check_small_qk_wlqk(n, out, inn))

    n, out, inn = from_masks([2, 28, 1, 1, 1])
    r = check_variants(n, out, inn)
    print(f"V1D-2 n=5 SC ori: ori={is_oriented(n,out,inn)} sc={is_sc(n,out,inn)} res={ {k:r[k] for k in ['min_qk','v1d','v1d_2','v1d_2_fail_pair']} }")
    print("  Small-QK WLQK val:", check_small_qk_wlqk(n, out, inn))

    n, out, inn = from_masks([2, 4, 113, 2, 10, 10, 10])
    r = check_variants(n, out, inn)
    print(f"V-Avoid n=7 SC ori: ori={is_oriented(n,out,inn)} sc={is_sc(n,out,inn)} res={ {k:r[k] for k in ['min_qk','v1d','vavoid','vavoid_fail']} }")
    arcs = [(u, v) for u in range(n) for v in range(n) if (out[u] >> v) & 1]
    min_sc_arcs = list(arcs)
    changed = True
    while changed:
        changed = False
        for a in list(min_sc_arcs):
            cand = [e for e in min_sc_arcs if e != a]
            nn, oo, ii = from_arcs(n, cand)
            if is_source_free(nn, ii) and is_sc(nn, oo, ii) and not check_variants(nn, oo, ii)["vavoid"]:
                min_sc_arcs = cand
                changed = True
                break
    print(f"  Arc-minimal SC oriented V-Avoid n=7 ({len(min_sc_arcs)} arcs): {min_sc_arcs}")

    n, out, inn = from_masks([66, 65, 0, 0, 0, 94, 32])
    arcs_d = [(u, v) for u in range(n) for v in range(n) if (out[u] >> v) & 1]
    min_d_arcs = list(arcs_d)
    changed = True
    while changed:
        changed = False
        for a in list(min_d_arcs):
            cand = [e for e in min_d_arcs if e != a]
            nn, oo, ii = from_arcs(n, cand)
            if is_source_free(nn, ii) and not check_variants(nn, oo, ii)["vavoid"]:
                min_d_arcs = cand
                changed = True
                break
    nn, oo, ii = from_arcs(n, min_d_arcs)
    print(f"  Arc-minimal general V-Avoid n=7 ({len(min_d_arcs)} arcs, ori={is_oriented(nn,oo,ii)}): {min_d_arcs}")

    print("\n=== 2. INFINITE SC ORIENTED V-AVOID REFUTATION FAMILY (n = k + 4, k >= 3) ===")
    for k in [3, 4, 5, 6]:
        nn = k + 4
        fa = [(0, 1), (1, 2), (2, 0), (3, 1)]
        for j in range(k):
            v = 4 + j
            fa += [(2, v), (v, 1), (v, 3)]
        nn, oo, ii = from_arcs(nn, fa)
        qks, _, _ = enumerate_qks(nn, oo, ii)
        avoid2 = [q.bit_count() for q in qks if not ((q >> 2) & 1)]
        print(f"  k={k}, n={nn}, cap={nn//2}, ori={is_oriented(nn,oo,ii)}, sc={is_sc(nn,oo,ii)}, "
              f"min_qk={min(q.bit_count() for q in qks)}, min_avoid_v2={min(avoid2)} (deficit={min(avoid2) - nn//2})")

    print("\n=== 3. SMALL-QK WLQK CHECK (n=4..10) ===")
    rng = random.Random(7)
    min_wlqk = 1.0
    worst_g = None
    for n_try in range(4, 11):
        for _ in range(150):
            arcs = []
            for v in range(n_try):
                u = rng.randrange(n_try - 1)
                if u >= v: u += 1
                arcs.append((u, v))
            p = rng.choice([0.1, 0.25, 0.45])
            for u in range(n_try):
                for v in range(n_try):
                    if u != v and rng.random() < p:
                        arcs.append((u, v))
            nn, oo, ii = from_arcs(n_try, arcs)
            val = check_small_qk_wlqk(nn, oo, ii)
            if val is not None and val < min_wlqk - 1e-9:
                min_wlqk = val
                worst_g = (nn, oo)
    print(f"  Min Small-QK WLQK value across 1050 random digraphs (n=4..10): {min_wlqk:.6f}")
    if worst_g:
        print(f"  Worst graph: n={worst_g[0]}, out={worst_g[1]}")

    print("\n=== 4. TARGET 3: 2-LEVEL PETALS & NON-INDEPENDENT-SET CORES FOR Hd3_any ===")
    for m, r in [(2, 2), (2, 3), (3, 2)]:
        nn = 3 + 3 * m + 3 * m * r
        if nn > 24:
            continue
        fa = [(0, 1), (1, 2), (2, 0)]
        idx = 3
        mids = []
        for i in range(3):
            row = []
            for j in range(m):
                fa.append((i, idx))
                row.append(idx)
                idx += 1
            mids.append(row)
        for i in range(3):
            for u in mids[i]:
                for t in range(r):
                    fa.append((u, idx))
                    idx += 1
        nn, oo, ii = from_arcs(nn, fa)
        h = check_hd3(nn, oo, ii)
        v = check_variants(nn, oo, ii)
        print(f"  C3_2level(m={m},r={r}, n={nn}): hd3_any={h['hd3_any']} hd3_anymin={h['hd3_anymin']} "
              f"best_min_def={h['best_min_def']} | V1D={v['v1d']} min_qk={v['min_qk']}")

    for k in [3, 4]:
        nn = 5 + 2 * k + 3
        fa = [(i, (i + 1) % 5) for i in range(5)]
        idx = 5
        for base, cnt in [(0, k), (1, k), (2, 1), (3, 1), (4, 1)]:
            for _ in range(cnt):
                fa.append((base, idx)); idx += 1
        nn, oo, ii = from_arcs(nn, fa)
        h = check_hd3(nn, oo, ii)
        v = check_variants(nn, oo, ii)
        print(f"  C5_adj_heavy(k={k}, n={nn}): hd3_any={h['hd3_any']} hd3_anymin={h['hd3_anymin']} "
              f"best_min_def={h['best_min_def']} | V1D={v['v1d']} min_qk={v['min_qk']}")

    for k in [3, 4]:
        nn = 6 + 2 + 2 * k
        fa = [(i, (i + 1) % 6) for i in range(6)] + [(0, 6), (3, 7)]
        idx = 8
        for base in [6, 7]:
            for _ in range(k):
                fa.append((base, idx)); idx += 1
        nn, oo, ii = from_arcs(nn, fa)
        h = check_hd3(nn, oo, ii)
        v = check_variants(nn, oo, ii)
        print(f"  C6_2level_opp(k={k}, n={nn}): hd3_any={h['hd3_any']} hd3_anymin={h['hd3_anymin']} "
              f"best_min_def={h['best_min_def']} | V1D={v['v1d']} min_qk={v['min_qk']}")

    for k in [3, 4]:
        nn = 6 + 3 * k
        fa = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)]
        idx = 6
        for i in range(3):
            for _ in range(k):
                fa.append((3 + i, idx))
                fa.append((idx, (i + 1) % 3))
                idx += 1
        nn, oo, ii = from_arcs(nn, fa)
        h = check_hd3(nn, oo, ii)
        v = check_variants(nn, oo, ii)
        print(f"  SC_C3_2level_back(k={k}, n={nn}): sc={is_sc(nn,oo,ii)} hd3_any={h['hd3_any']} "
              f"hd3_anymin={h['hd3_anymin']} best_min_def={h['best_min_def']} | V1D={v['v1d']} min_qk={v['min_qk']}")

if __name__ == "__main__":
    main()
