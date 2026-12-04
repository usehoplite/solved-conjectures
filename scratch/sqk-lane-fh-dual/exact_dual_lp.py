#!/usr/bin/env python3
"""Exact Fraction Primal-Dual LP solver for Fractional Handshaking (FH) and Dual-LP analyzer."""
from fractions import Fraction
import random

def get_qks(n, out_mask, in_mask):
    full = (1 << n) - 1
    qks = []
    def rec(idx, cur, forbid):
        if idx == n:
            if cur == 0:
                return
            cov1 = cur
            m = cur
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                m ^= lsb
                cov1 |= out_mask[u]
            cov2 = cov1
            m = cov1
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                m ^= lsb
                cov2 |= out_mask[u]
            if cov2 == full:
                qks.append(cur)
            return
        rec(idx + 1, cur, forbid)
        if not (forbid & (1 << idx)):
            nf = forbid | (1 << idx) | out_mask[idx] | in_mask[idx]
            rec(idx + 1, cur | (1 << idx), nf)
    rec(0, 0, 0)
    return qks

def qk_cov1(q, out_mask):
    c = q
    m = q
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        m ^= lsb
        c |= out_mask[u]
    return c

def out2_closed(u, out_mask):
    s = out_mask[u] | (1 << u)
    m = out_mask[u]
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        m ^= lsb
        s |= out_mask[v]
    return s

def blockers(u, out_mask, in_mask):
    return in_mask[u] & ~out2_closed(u, out_mask)

def simplex_exact(c, A_ub, b_ub, A_eq=None, b_eq=None):
    m_ub = len(A_ub)
    m_eq = len(A_eq) if A_eq else 0
    n = len(c)
    rows = []
    rhs = []
    row_type = []
    for i in range(m_ub):
        r = [Fraction(v) for v in A_ub[i]]
        b = Fraction(b_ub[i])
        rows.append(r)
        rhs.append(b)
        row_type.append(('ub', i))
    for i in range(m_eq):
        r = [Fraction(v) for v in A_eq[i]]
        b = Fraction(b_eq[i])
        if b < 0:
            r = [-v for v in r]
            b = -b
            row_type.append(('eq_neg', i))
        else:
            row_type.append(('eq', i))
        rows.append(r)
        rhs.append(b)

    m = len(rows)
    num_slacks = m_ub
    art_cols = []
    basis = [-1] * m
    total_cols = n + num_slacks
    for i in range(m):
        if row_type[i][0] == 'ub' and rhs[i] >= 0:
            basis[i] = n + row_type[i][1]
        else:
            art_cols.append((i, total_cols))
            basis[i] = total_cols
            total_cols += 1

    T = [[Fraction(0)] * (total_cols + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(n):
            T[i][j] = rows[i][j]
        if row_type[i][0] == 'ub':
            T[i][n + row_type[i][1]] = Fraction(1)
            if rhs[i] < 0:
                for j in range(total_cols):
                    T[i][j] = -T[i][j]
                rhs[i] = -rhs[i]
        T[i][total_cols] = rhs[i]
    for (row_idx, col_idx) in art_cols:
        T[row_idx][col_idx] = Fraction(1)

    def pivot(pr, pc):
        pv = T[pr][pc]
        for j in range(total_cols + 1):
            T[pr][j] /= pv
        for i in range(m + 1):
            if i == pr:
                continue
            f = T[i][pc]
            if f != 0:
                for j in range(total_cols + 1):
                    T[i][j] -= f * T[pr][j]
        basis[pr] = pc

    def run_simplex(allowed_cols):
        while True:
            pc = -1
            for j in allowed_cols:
                if T[m][j] < 0:
                    pc = j
                    break
            if pc == -1:
                return True
            pr = -1
            best_ratio = None
            for i in range(m):
                if T[i][pc] > 0:
                    ratio = T[i][total_cols] / T[i][pc]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[pr]):
                        best_ratio = ratio
                        pr = i
            if pr == -1:
                return False
            pivot(pr, pc)

    if art_cols:
        for j in range(total_cols + 1):
            T[m][j] = Fraction(0)
        for (_, col_idx) in art_cols:
            T[m][col_idx] = Fraction(1)
        for (row_idx, _) in art_cols:
            for j in range(total_cols + 1):
                T[m][j] -= T[row_idx][j]
        run_simplex(range(total_cols))
        if T[m][total_cols] != 0:
            return None
        art_set = {col_idx for (_, col_idx) in art_cols}
        for i in range(m):
            if basis[i] in art_set:
                for j in range(n + num_slacks):
                    if T[i][j] != 0:
                        pivot(i, j)
                        break

    for j in range(total_cols + 1):
        T[m][j] = Fraction(0)
    for j in range(n):
        T[m][j] = -Fraction(c[j])
    for i in range(m):
        bc = basis[i]
        if bc < n and T[m][bc] != 0:
            f = T[m][bc]
            for j in range(total_cols + 1):
                T[m][j] -= f * T[i][j]

    ok = run_simplex(range(n + num_slacks))
    if not ok:
        return None

    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][total_cols]
    opt_val = T[m][total_cols]
    dual_ub = [Fraction(0)] * m_ub
    for i in range(m_ub):
        sign = -1 if Fraction(b_ub[i]) < 0 else 1
        dual_ub[i] = sign * T[m][n + i]
    return opt_val, x, dual_ub

def solve_fh_exact(n, covs_per_v):
    for x in range(n):
        if not covs_per_v[x]:
            return Fraction(0), None, None

    uniq = [sorted(set(covs_per_v[x])) for x in range(n)]
    var_idx = {}
    num_vars = 1
    for x in range(n):
        for i in range(len(uniq[x])):
            var_idx[(x, i)] = num_vars
            num_vars += 1

    c = [Fraction(0)] * num_vars
    c[0] = Fraction(1)

    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    A_ub = []
    b_ub = []
    for (x, y) in pairs:
        row = [Fraction(0)] * num_vars
        row[0] = Fraction(1)
        for i, cov in enumerate(uniq[x]):
            if (cov >> y) & 1:
                row[var_idx[(x, i)]] = Fraction(-1)
        for i, cov in enumerate(uniq[y]):
            if (cov >> x) & 1:
                row[var_idx[(y, i)]] = Fraction(-1)
        A_ub.append(row)
        b_ub.append(Fraction(0))

    A_eq = []
    b_eq = []
    for x in range(n):
        row = [Fraction(0)] * num_vars
        for i in range(len(uniq[x])):
            row[var_idx[(x, i)]] = Fraction(1)
        A_eq.append(row)
        b_eq.append(Fraction(1))

    res = simplex_exact(c, A_ub, b_ub, A_eq, b_eq)
    assert res is not None
    opt_val, sol, dual_ub = res

    W = [[Fraction(0)] * n for _ in range(n)]
    total_w = Fraction(0)
    for idx, (x, y) in enumerate(pairs):
        w = dual_ub[idx]
        assert w >= 0
        W[x][y] = W[y][x] = w
        total_w += w
    assert total_w == 1, f"sum W = {total_w}"

    dual_obj = Fraction(0)
    for x in range(n):
        best_x = max(
            sum(W[x][y] for y in range(n) if y != x and ((cov >> y) & 1))
            for cov in uniq[x]
        )
        dual_obj += best_x
    assert dual_obj == opt_val, f"Strong duality mismatch: primal={opt_val}, dual={dual_obj}"

    mu = {}
    for x in range(n):
        mu[x] = {}
        s = Fraction(0)
        for i, cov in enumerate(uniq[x]):
            val = sol[var_idx[(x, i)]]
            assert val >= 0
            if val > 0:
                mu[x][cov] = val
            s += val
        assert s == 1
    for (x, y) in pairs:
        cov_xy = sum(p for cov, p in mu[x].items() if (cov >> y) & 1) + \
                 sum(p for cov, p in mu[y].items() if (cov >> x) & 1)
        assert cov_xy >= opt_val

    return opt_val, mu, W

def analyze_dual(name, n, arcs, restrict_cx=False):
    out_mask = [0] * n
    in_mask = [0] * n
    for u, v in arcs:
        out_mask[u] |= (1 << v)
        in_mask[v] |= (1 << u)
    qks = get_qks(n, out_mask, in_mask)
    covs = [qk_cov1(q, out_mask) for q in qks]
    fam = [[] for _ in range(n)]
    for x in range(n):
        bx = blockers(x, out_mask, in_mask)
        for q, c in zip(qks, covs):
            if (c >> x) & 1:
                if not restrict_cx or ((q >> x) & 1) or (q & bx):
                    fam[x].append(c)
    val, mu, W = solve_fh_exact(n, fam)
    full = (1 << n) - 1
    print(f"=== {name} (n={n}, |Q|={len(qks)}, restrict_cx={restrict_cx}) => exact val_FH = {val} ===")
    total_T = Fraction(0)
    total_S = Fraction(0)
    for x in range(n):
        bx = blockers(x, out_mask, in_mask)
        mx = full & ~(out_mask[x] | in_mask[x] | (1 << x))
        Tx = sum(W[x][y] for y in range(n) if (out_mask[x] >> y) & 1) + \
             Fraction(1, 2) * sum(W[x][y] for y in range(n) if (mx >> y) & 1)
        Sx = max(sum(W[x][y] for y in range(n) if y != x and ((c >> y) & 1)) for c in fam[x])
        total_T += Tx
        total_S += Sx
        diff = Sx - Tx
        w_deg = sum(W[x])
        if w_deg > 0 or bx != 0:
            b_list = [u for u in range(n) if (bx >> u) & 1]
            print(f"  v={x}: B={b_list} degW={w_deg}  S(x)={Sx}  T(x)={Tx}  S-T={diff}")
    print(f"  TOTAL: sum S(x) = {total_S}, sum T(x) = {total_T}, sum(S-T) = {total_S - total_T}")
    nz = [(i, j, W[i][j]) for i in range(n) for j in range(i + 1, n) if W[i][j] > 0]
    print(f"  Nonzero W pairs ({len(nz)}): " + ", ".join(f"({i},{j}):{w}" for i, j, w in nz))
    return val, W

if __name__ == "__main__":
    arcs_p7 = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    analyze_dual("Paley_7", 7, arcs_p7)

    rng = random.Random(7)
    found = 0
    for trial in range(400):
        n = 8
        arcs = []
        for a, b in [(0, 4), (4, 8)]:
            for i in range(a, b):
                for j in range(i + 1, b):
                    if rng.random() < 0.5:
                        arcs.append((i, j))
                    else:
                        arcs.append((j, i))
        for i in range(4):
            for j in range(4, 8):
                r = rng.random()
                if r < 0.35:
                    arcs.append((i, j))
                elif r < 0.70:
                    arcs.append((j, i))
        out_m = [0] * n; in_m = [0] * n
        for u, v in arcs:
            out_m[u] |= (1 << v); in_m[v] |= (1 << u)
        if any(in_m[x] == 0 for x in range(n)):
            continue
        if not any(blockers(x, out_m, in_m) != 0 for x in range(n)):
            continue
        qks = get_qks(n, out_m, in_m)
        covs = [qk_cov1(q, out_m) for q in qks]
        fam = [[c for c in covs if (c >> x) & 1] for x in range(n)]
        val, _, _ = solve_fh_exact(n, fam)
        if val == 1:
            analyze_dual(f"Tight CoBip(4,4) #{found+1}", n, arcs)
            found += 1
            if found >= 3:
                break
