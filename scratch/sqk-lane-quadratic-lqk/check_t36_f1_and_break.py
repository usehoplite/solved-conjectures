#!/usr/bin/env python3
"""
Exact verification of:
1. F_1(T_36) on the 36-vertex Brandt-Grundbacher tournament T_36.
2. Generalized Break Digraph Quadratic LQK (Theorem 1) across 300 random
   digraphs with D[S] having no cycle >= 3 and D[T] semicomplete (2-cycles allowed).
"""

import random
from fractions import Fraction


def build_t36():
    verts = [(i, j, k) for i in range(4) for j in (1, 2, 3) for k in (1, 2, 3)]
    idx = {v: r for r, v in enumerate(verts)}
    n = len(verts)
    cyc_next = lambda x: (x % 3) + 1
    cyc_prev = lambda x: ((x - 2) % 3) + 1
    adj = [0] * n

    def add(u, v):
        adj[idx[u]] |= (1 << idx[v])

    for i in range(4):
        for j in (1, 2, 3):
            for k in (1, 2, 3):
                add((i, j, k), (i, j, cyc_next(k)))
    for i in range(4):
        for j in (1, 2, 3):
            for k1 in (1, 2, 3):
                for k2 in (1, 2, 3):
                    add((i, j, k1), (i, cyc_next(j), k2))
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            for l in (1, 2, 3):
                for r in (1, 2, 3):
                    add((0, j, k), (j, l, r))
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            for l in (1, 2, 3):
                for r in (1, 2, 3):
                    if k == l:
                        add((0, j, k), (cyc_prev(j), l, r))
                    else:
                        add((cyc_prev(j), l, r), (0, j, k))
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            for r in (1, 2, 3):
                for l in (1, 2, 3):
                    if k == l:
                        add((0, j, k), (cyc_next(j), r, l))
                    else:
                        add((cyc_next(j), r, l), (0, j, k))
    for j in (1, 2, 3):
        for k in (1, 2, 3):
            for r1 in (1, 2, 3):
                for r2 in (1, 2, 3):
                    for l in (1, 2, 3):
                        if k == cyc_prev(l):
                            add((j, k, r1), (cyc_prev(j), r2, l))
                        else:
                            add((cyc_prev(j), r2, l), (j, k, r1))

    for u in range(n):
        assert not ((adj[u] >> u) & 1)
        for v in range(u + 1, n):
            assert ((adj[u] >> v) & 1) + ((adj[v] >> u) & 1) == 1
    return verts, adj


def check_f1_t36():
    verts, adj = build_t36()
    n = 36
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)

    kings = []
    for u in range(n):
        c1 = (1 << u) | adj[u]
        c2 = c1
        m = adj[u]
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            c2 |= adj[w]
            m ^= lsb
        if c2 == full:
            kings.append(u)

    f1_verts = set()
    witness = {}
    for v in range(n):
        hv = in_adj[v]
        m = hv
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            c1 = (1 << u) | (adj[u] & hv)
            c2 = c1
            o = adj[u] & hv
            while o:
                lb = o & -o
                w = lb.bit_length() - 1
                c2 |= (adj[w] & hv)
                o ^= lb
            if (c2 & hv) == hv:
                f1_verts.add(u)
                if u not in witness:
                    witness[u] = v

    central = set(r for r, v in enumerate(verts) if v[0] == 0)
    outer = set(r for r, v in enumerate(verts) if v[0] != 0)
    print("=== 1. F_1(T_36) Analysis ===")
    print(f"Total kings of T_36: {len(kings)} / 36")
    print(f"|F_1(T_36)| = {len(f1_verts)} / 36")
    print(f"Central_9 in F_1(T_36): {len(central & f1_verts)} / 9")
    print(f"Outer_27  in F_1(T_36): {len(outer & f1_verts)} / 27")
    if central <= f1_verts:
        sample_c = sorted(central)[0]
        print(f"  Sample witness: central vertex {verts[sample_c]} is a king of N^-({verts[witness[sample_c]]})")
    assert f1_verts == set(range(36)), "Expected F_1(T_36) == V(T_36)!"
    print("[PASS] F_1(T_36) = ALL 36 vertices (including ALL 9 non-Banks central vertices)!")


def has_cycle_ge3(n, out):
    for s in range(n):
        for u in range(n):
            if not ((out[s] >> u) & 1):
                continue
            vis = (1 << s) | (1 << u)
            stack = []
            for w in range(n):
                if w != s and ((out[u] >> w) & 1):
                    stack.append(w)
                    vis |= (1 << w)
            while stack:
                x = stack.pop()
                if (out[x] >> s) & 1:
                    return True
                for y in range(n):
                    if ((out[x] >> y) & 1) and not ((vis >> y) & 1):
                        vis |= (1 << y)
                        stack.append(y)
    return False


def cov1(out, Q):
    c = Q
    m = Q
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        c |= out[v]
        m ^= lsb
    return c


def cov2(out, Q):
    return cov1(out, cov1(out, Q))


def is_indep(out, Q):
    m = Q
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        if out[v] & Q:
            return False
        m ^= lsb
    return True


def find_all_1kernels(n, out, submask):
    verts = [v for v in range(n) if (submask >> v) & 1]
    res = []

    def dfs(Q, cov, rem):
        uncov = submask & ~cov
        if uncov == 0:
            res.append(Q)
            return
        if rem == 0:
            return
        v = (uncov & -uncov).bit_length() - 1
        cands = 0
        m = rem
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if u == v or ((out[u] >> v) & 1):
                cands |= lsb
            m ^= lsb
        cur_rem = rem
        while cands:
            lsb = cands & -cands
            u = lsb.bit_length() - 1
            cands ^= lsb
            nb = lsb | out[u]
            for w in verts:
                if (out[w] >> u) & 1:
                    nb |= (1 << w)
            dfs(Q | lsb, cov | lsb | out[u], cur_rem & ~nb)
            cur_rem &= ~lsb

    dfs(0, 0, submask)
    return res


def check_generalized_break():
    print("\n=== 2. Verifying Theorem 1 (Generalized Break Digraph Quadratic LQK) ===")
    rng = random.Random(20261203)
    tested = 0
    for trial in range(300):
        s_sz = rng.randint(1, 5)
        t_sz = rng.randint(2, 6)
        n = s_sz + t_sz
        full = (1 << n) - 1
        S_mask = (1 << s_sz) - 1
        out = [0] * n

        comp = [rng.randint(0, max(0, s_sz - 2)) for _ in range(s_sz)]
        by_c = {}
        for u in range(s_sz):
            by_c.setdefault(comp[u], []).append(u)
        for nodes in by_c.values():
            for i in range(1, len(nodes)):
                p = nodes[rng.randint(0, i - 1)]
                u = nodes[i]
                out[p] |= (1 << u)
                out[u] |= (1 << p)
        for u in range(s_sz):
            for v in range(s_sz):
                if comp[u] < comp[v] and rng.random() < 0.5:
                    out[u] |= (1 << v)
        assert not has_cycle_ge3(s_sz, out)

        for u in range(s_sz, n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.15:
                    out[u] |= (1 << v)
                    out[v] |= (1 << u)
                elif r < 0.575:
                    out[u] |= (1 << v)
                else:
                    out[v] |= (1 << u)

        p_st = rng.uniform(0.2, 0.85)
        for u in range(s_sz):
            for v in range(s_sz, n):
                if rng.random() < p_st:
                    r = rng.random()
                    if r < 0.15:
                        out[u] |= (1 << v)
                        out[v] |= (1 << u)
                    elif r < 0.575:
                        out[u] |= (1 << v)
                    else:
                        out[v] |= (1 << u)

        special_covs = set()
        for mask in range(1, 1 << s_sz):
            if is_indep(out, mask) and cov2(out, mask) == full:
                special_covs.add(cov1(out, mask))
        for v in range(s_sz, n):
            nb_v = (1 << v) | out[v]
            for u in range(n):
                if (out[u] >> v) & 1:
                    nb_v |= (1 << u)
            mv = S_mask & ~nb_v
            for A in find_all_1kernels(n, out, mv):
                Q = (1 << v) | A
                if is_indep(out, Q) and cov2(out, Q) == full:
                    special_covs.add(cov1(out, Q))

        assert len(special_covs) > 0, "No special QK found!"

        for wt_i in range(25):
            if wt_i == 0:
                w = [1] * n
            elif wt_i < 10:
                w = [rng.randint(0, 5) for _ in range(n)]
            else:
                w = [0] * n
                k = rng.randint(2, min(n, 5))
                for _ in range(k):
                    w[rng.randint(0, n - 1)] += rng.randint(1, 4)
            tot = sum(w)
            if tot == 0:
                w[0] = 1
                tot = 1
            f = [Fraction(x, tot) for x in w]
            rhs = Fraction(1, 2) + Fraction(1, 2) * sum(x * x for x in f)
            best = max(sum(f[i] for i in range(n) if (m >> i) & 1) for m in special_covs)
            assert best >= rhs, f"VIOLATION on trial {trial}: best={best} < rhs={rhs}"
        tested += 1
    print(f"[PASS] All {tested} random generalized break digraphs (7,500 exact Fraction weight checks) satisfied Special-QK Quadratic LQK!")


if __name__ == "__main__":
    check_f1_t36()
    check_generalized_break()
