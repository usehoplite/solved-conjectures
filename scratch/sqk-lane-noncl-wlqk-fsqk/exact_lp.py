from fractions import Fraction


def solve_lp_min_max_game(A):
    """
    Given m x n matrix A of Fractions (rows = actions i, cols = states j),
    solves:
      v = min_{w in Delta_n} max_{i in [m]} (A w)_i
        = max_{p in Delta_m} min_{j in [n]} (p^T A)_j
    Returns (v, w_opt, p_opt) with exact Fractions, verified by primal=dual.
    """
    m = len(A)
    n = len(A[0])
    min_a = min(A[i][j] for i in range(m) for j in range(n))
    shift = Fraction(1) - min_a if min_a <= 0 else Fraction(0)
    cols = n + m
    tab = []
    for i in range(m):
        row = [A[i][j] + shift for j in range(n)] + [Fraction(0)] * m + [Fraction(1)]
        row[n + i] = Fraction(1)
        tab.append(row)
    obj = [Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)]
    tab.append(obj)
    basis = [n + i for i in range(m)]

    while True:
        enter = -1
        for c in range(cols):
            if tab[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            a = tab[r][enter]
            if a > 0:
                ratio = tab[r][cols] / a
                if best_ratio is None or ratio < best_ratio or (
                    ratio == best_ratio and basis[r] < basis[leave]
                ):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded LP"
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(cols + 1)]
        basis[leave] = enter

    y = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            y[basis[r]] = tab[r][cols]
    sum_y = sum(y)
    assert sum_y > 0
    w = [yj / sum_y for yj in y]
    v_shifted = Fraction(1) / sum_y
    v = v_shifted - shift

    z = [tab[m][n + i] for i in range(m)]
    sum_z = sum(z)
    assert sum_z == sum_y
    p = [zi / sum_z for zi in z]

    assert sum(w) == 1 and all(x >= 0 for x in w)
    assert sum(p) == 1 and all(x >= 0 for x in p)
    primal_val = max(sum(A[i][j] * w[j] for j in range(n)) for i in range(m))
    dual_val = min(sum(p[i] * A[i][j] for i in range(m)) for j in range(n))
    assert primal_val == v and dual_val == v, (primal_val, dual_val, v)
    return v, w, p


def solve_lp_max_min_game(A):
    neg_A = [[-A[i][j] for j in range(len(A[0]))] for i in range(len(A))]
    neg_v, w, p = solve_lp_min_max_game(neg_A)
    return -neg_v, w, p


def is_source_free(n, adj):
    for v in range(n):
        if not any((adj[u] >> v) & 1 for u in range(n)):
            return False
    return True


def is_oriented(n, adj):
    for u in range(n):
        if (adj[u] >> u) & 1:
            return False
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                return False
    return True


def closed_out_nbrs(n, adj, mask):
    out = mask
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        out |= adj[u]
        m ^= lsb
    return out


def two_step_out_nbrs(n, adj, mask):
    n1 = closed_out_nbrs(n, adj, mask)
    return closed_out_nbrs(n, adj, n1)


def is_independent(n, adj, mask):
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lsb
    return True


def is_qk(n, adj, mask):
    if not is_independent(n, adj, mask):
        return False
    full = (1 << n) - 1
    return two_step_out_nbrs(n, adj, mask) == full


def in_mask(n, adj):
    inm = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                inm[v] |= (1 << u)
    return inm


def build_t10():
    adj0 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]
    return 10, adj0


def build_blowup(n0, adj0, sizes):
    n = sum(sizes)
    adj = [0] * n
    offsets = []
    cur = 0
    for s in sizes:
        offsets.append(cur)
        cur += s
    for i in range(n0):
        si = sizes[i]
        oi = offsets[i]
        for a in range(si):
            for step in range(1, (si - 1) // 2 + 1):
                b = (a + step) % si
                adj[oi + a] |= (1 << (oi + b))
        for j in range(n0):
            if (adj0[i] >> j) & 1:
                sj = sizes[j]
                oj = offsets[j]
                for a in range(si):
                    for b in range(sj):
                        adj[oi + a] |= (1 << (oj + b))
    return n, adj


def build_t32():
    n0, adj0 = build_t10()
    return build_blowup(n0, adj0, [1, 1, 5, 5, 1, 1, 5, 5, 3, 5])
