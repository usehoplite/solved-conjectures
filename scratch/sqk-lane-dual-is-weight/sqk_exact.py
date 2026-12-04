#!/usr/bin/env python3
"""Exact Fraction toolkit for Dual-LP IS-Support FSQK."""

from fractions import Fraction


def out_adj(n, arcs):
    adj = [0] * n
    for u, v in arcs:
        if u != v:
            adj[u] |= (1 << v)
    return adj


def in_adj(n, adj):
    radj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            radj[v] |= (1 << u)
            m ^= lsb
    return radj


def is_source_free(n, adj):
    radj = in_adj(n, adj)
    return all(radj[v] != 0 for v in range(n))


def is_indep(mask, adj):
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lsb
    return True


def dom2(mask, adj, submask=None):
    if submask is None:
        submask = (1 << len(adj)) - 1
    d1 = mask
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        d1 |= (adj[u] & submask)
        m ^= lsb
    d2 = d1
    m = d1 & ~mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        d2 |= (adj[u] & submask)
        m ^= lsb
    return d2


def is_qk(mask, n, adj, submask=None):
    if submask is None:
        submask = (1 << n) - 1
    if mask & ~submask:
        return False
    if not is_indep(mask, adj):
        return False
    return dom2(mask, adj, submask) == submask


def enumerate_qks(n, adj, submask=None):
    """Enumerate all quasi-kernels of D[submask] via backtracking."""
    if submask is None:
        submask = (1 << n) - 1
    if submask == 0:
        return [0]
    radj = in_adj(n, adj)
    a = [adj[v] & submask for v in range(n)]
    ra = [radj[v] & submask for v in range(n)]
    undir = [a[v] | ra[v] for v in range(n)]
    verts = [v for v in range(n) if (submask >> v) & 1]

    in2 = [0] * n
    for v in verts:
        s2 = ra[v] | (1 << v)
        m = ra[v]
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            s2 |= ra[u]
            m ^= lsb
        in2[v] = s2

    def dom2_sub(mask):
        d1 = mask
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            d1 |= a[u]
            m ^= lsb
        d2 = d1
        m = d1 & ~mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            d2 |= a[u]
            m ^= lsb
        return d2

    seen = set()
    qks = []

    def bt(cur_mask, avail_mask):
        d2 = dom2_sub(cur_mask)
        uncov = submask & ~d2
        if uncov == 0:
            if cur_mask not in seen:
                seen.add(cur_mask)
                qks.append(cur_mask)
            m = avail_mask
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                m ^= lsb
                higher = avail_mask & ~((1 << (v + 1)) - 1)
                bt(cur_mask | (1 << v), higher & ~undir[v])
            return
        best_v = -1
        best_cnt = 10**9
        m = uncov
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            c = (in2[v] & avail_mask).bit_count()
            if c == 0:
                return
            if c < best_cnt:
                best_cnt = c
                best_v = v
                if c == 1:
                    break
        cand = in2[best_v] & avail_mask
        rem_avail = avail_mask
        m = cand
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            rem_avail &= ~(1 << u)
            bt(cur_mask | (1 << u), rem_avail & ~undir[u])

    bt(0, submask)
    return sorted(qks)


def solve_fsqk_exact(verts, qks):
    """
    Compute exact Fraction val_FSQK(D; verts) = min_{mu in Delta(qks)} max_{v in verts} Pr[v in F]
    = max_{w in Delta(verts)} min_{F in qks} w(F cap verts).
    Verifies primal == dual exactly.
    """
    k = len(verts)
    if k == 0:
        return Fraction(0), {qks[0]: Fraction(1)}, {}
    vmask = 0
    for v in verts:
        vmask |= (1 << v)
    for F in qks:
        if (F & vmask) == 0:
            return Fraction(0), {F: Fraction(1)}, {v: Fraction(1, k) for v in verts}

    seen_proj = {}
    proj_qks = []
    for F in qks:
        p = F & vmask
        if p not in seen_proj:
            seen_proj[p] = F
            proj_qks.append((p, F))
    proj_qks.sort(key=lambda x: x[0].bit_count())
    minimal = []
    for p, F in proj_qks:
        if any((mp & p) == mp for mp, _ in minimal):
            continue
        minimal.append((p, F))

    num_q = len(minimal)
    ncols = num_q + k
    tab = [[Fraction(0)] * (ncols + 1) for _ in range(k + 1)]
    for i, v in enumerate(verts):
        for j, (p, _) in enumerate(minimal):
            if (p >> v) & 1:
                tab[i][j] = Fraction(1)
        tab[i][num_q + i] = Fraction(1)
        tab[i][ncols] = Fraction(1)
    for j in range(num_q):
        tab[k][j] = Fraction(-1)

    basis = [num_q + i for i in range(k)]

    while True:
        enter = -1
        for col in range(ncols):
            if tab[k][col] < 0:
                enter = col
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(k):
            a = tab[i][enter]
            if a > 0:
                r = tab[i][ncols] / a
                if best_ratio is None or r < best_ratio or (r == best_ratio and basis[i] < basis[leave]):
                    best_ratio = r
                    leave = i
        assert leave != -1, "Unbounded LP"
        piv = tab[leave][enter]
        row_l = tab[leave]
        for col in range(ncols + 1):
            row_l[col] /= piv
        for i in range(k + 1):
            if i == leave:
                continue
            factor = tab[i][enter]
            if factor != 0:
                row_i = tab[i]
                for col in range(ncols + 1):
                    row_i[col] -= factor * row_l[col]
        basis[leave] = enter

    opt_sum_p = tab[k][ncols]
    assert opt_sum_p > 0
    val = Fraction(1) / opt_sum_p

    p_vals = [Fraction(0)] * num_q
    for i in range(k):
        if basis[i] < num_q:
            p_vals[basis[i]] = tab[i][ncols]
    mu = {}
    for j, (_, F) in enumerate(minimal):
        if p_vals[j] > 0:
            mu[F] = p_vals[j] * val

    y_vals = [tab[k][num_q + i] for i in range(k)]
    sum_y = sum(y_vals)
    assert sum_y == opt_sum_p
    w = {verts[i]: y_vals[i] / sum_y for i in range(k)}

    assert sum(mu.values()) == 1
    assert all(prob > 0 for prob in mu.values())
    max_pr = max(sum(prob for F, prob in mu.items() if (F >> v) & 1) for v in verts)
    assert max_pr == val, f"Primal mismatch: {max_pr} != {val}"
    assert sum(w.values()) == 1
    assert all(wt >= 0 for wt in w.values())
    min_w = min(sum(w[v] for v in verts if (F >> v) & 1) for F in qks)
    assert min_w == val, f"Dual mismatch: {min_w} != {val}"

    return val, mu, w


def build_paley7_plus():
    """14-vertex Paley_7^+ : U = {0..6}, Q = {7..13}."""
    arcs = []
    qr = {1, 2, 4}
    for i in range(7):
        for d in qr:
            arcs.append((i, (i + d) % 7))
        arcs.append((i, 7 + i))
    return 14, out_adj(14, arcs), list(range(7, 14))


def build_lane47_21v_c7():
    """21-vertex C_7 (0,0,7) witness from Lane 47 (sc_d7e6f40d632fc2ce8a52de7e234de079a7651c95ce875f62c459a4ff2913a74e)."""
    arcs = []
    qr = {1, 2, 4}
    for i in range(7):
        for d in qr:
            arcs.append((i, (i + d) % 7))
        arcs.append((i, 7 + i))
        arcs.append((14 + i, i))
        arcs.append((14 + i, 14 + (i + 1) % 7))
        arcs.append((7 + (i + 1) % 7, 14 + i))
        arcs.append((7 + (i + 2) % 7, 14 + i))
    return 21, out_adj(21, arcs), list(range(7, 14))


if __name__ == "__main__":
    n, adj, Q = build_paley7_plus()
    qks = enumerate_qks(n, adj)
    val_all, mu_all, w_all = solve_fsqk_exact(list(range(n)), qks)
    val_Q, mu_Q, w_Q = solve_fsqk_exact(Q, qks)
    print(f"Paley_7^+: n={n}, |Q(D)|={len(qks)}, val_FSQK={val_all}, val_Q={val_Q}")

    n2, adj2, Q2 = build_lane47_21v_c7()
    qks2 = enumerate_qks(n2, adj2)
    val2_all, _, _ = solve_fsqk_exact(list(range(n2)), qks2)
    val2_Q, _, w2_Q = solve_fsqk_exact(Q2, qks2)
    print(f"Lane47 21v C_7: n={n2}, |Q(D)|={len(qks2)}, val_FSQK={val2_all}, val_Q={val2_Q}")
