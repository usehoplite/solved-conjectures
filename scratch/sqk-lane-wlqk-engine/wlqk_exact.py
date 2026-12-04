"""Exact rational (Fraction) LP solver and analyzers for Plain WLQK and QK-vs-QK games."""
from fractions import Fraction


def find_all_qks(n, adj):
    """Find all quasi-kernels Q of digraph (n, adj) where adj[u] is bitmask of N^+(u)."""
    full = (1 << n) - 1
    out2 = [0] * n
    for u in range(n):
        m = (1 << u) | adj[u]
        a = adj[u]
        while a:
            lsb = a & -a
            v = lsb.bit_length() - 1
            m |= adj[v]
            a ^= lsb
        out2[u] = m

    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)

    qks = []

    def dfs(v, mask, forbid, cov2):
        if v == n:
            if cov2 == full:
                qks.append(mask)
            return
        dfs(v + 1, mask, forbid, cov2)
        if not ((forbid >> v) & 1):
            dfs(v + 1, mask | (1 << v), forbid | undir[v] | (1 << v), cov2 | out2[v])

    dfs(0, 0, 0, 0)
    return qks


def closed_out_mask(adj, q_mask):
    res = q_mask
    m = q_mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= adj[u]
        m ^= lsb
    return res


def in_neighbors(n, adj):
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    return in_adj


def is_source_free(n, adj):
    in_adj = in_neighbors(n, adj)
    return all(in_adj[v] != 0 for v in range(n))


def is_indom_free(n, adj):
    in_adj = in_neighbors(n, adj)
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                if (in_adj[u] & ~in_adj[v]) == 0:
                    return False
    return True


def blockers_of(n, adj, x):
    in_adj = in_neighbors(n, adj)
    out2 = (1 << x) | adj[x]
    a = adj[x]
    while a:
        lsb = a & -a
        v = lsb.bit_length() - 1
        out2 |= adj[v]
        a ^= lsb
    return in_adj[x] & ~out2


def nonadj_of(n, adj, x):
    in_adj = in_neighbors(n, adj)
    full = (1 << n) - 1
    return full & ~((1 << x) | adj[x] | in_adj[x])


def alpha_number(n, adj):
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    best = 0

    def dfs(v, sz, forbid):
        nonlocal best
        if sz > best:
            best = sz
        if sz + (n - v) <= best:
            return
        if v == n:
            return
        if not ((forbid >> v) & 1):
            dfs(v + 1, sz + 1, forbid | undir[v] | (1 << v))
        dfs(v + 1, sz, forbid)

    dfs(0, 0, 0)
    return best


def solve_zero_sum_game_exact(M):
    """
    Solve max_{x in Delta_m} min_{j in 0..k-1} (x^T M)_j = v
    using exact Fraction simplex (Bland's rule).
    Returns (v, x_star, y_star).
    """
    m = len(M)
    k = len(M[0])
    min_val = min(M[i][j] for i in range(m) for j in range(k))
    shift = Fraction(1) - min_val if min_val <= 0 else Fraction(0)
    A = [[Fraction(M[i][j]) + shift for j in range(k)] for i in range(m)]

    ncols = k + m + 1
    T = [[Fraction(0)] * ncols for _ in range(m + 1)]
    for i in range(m):
        for j in range(k):
            T[i][j] = A[i][j]
        T[i][k + i] = Fraction(1)
        T[i][k + m] = Fraction(1)
    for j in range(k):
        T[m][j] = Fraction(-1)

    basis = [k + i for i in range(m)]

    while True:
        enter = -1
        for col in range(k + m):
            if T[m][col] < 0:
                enter = col
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            if T[i][enter] > 0:
                ratio = T[i][k + m] / T[i][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        assert leave != -1
        piv = T[leave][enter]
        for col in range(ncols):
            T[leave][col] /= piv
        for i in range(m + 1):
            if i != leave and T[i][enter] != 0:
                fac = T[i][enter]
                for col in range(ncols):
                    T[i][col] -= fac * T[leave][col]
        basis[leave] = enter

    opt_z = T[m][k + m]
    assert opt_z > 0
    v_shifted = Fraction(1) / opt_z
    v = v_shifted - shift

    q = [Fraction(0)] * k
    for i in range(m):
        if basis[i] < k:
            q[basis[i]] = T[i][k + m]
    y_star = [val * v_shifted for val in q]

    p = [T[m][k + i] for i in range(m)]
    x_star = [val * v_shifted for val in p]

    assert sum(x_star) == 1 and all(xi >= 0 for xi in x_star)
    assert sum(y_star) == 1 and all(yj >= 0 for yj in y_star)
    for j in range(k):
        lhs = sum(x_star[i] * Fraction(M[i][j]) for i in range(m))
        assert lhs >= v
    for i in range(m):
        rhs = sum(Fraction(M[i][j]) * y_star[j] for j in range(k))
        assert rhs <= v

    return v, x_star, y_star


def solve_wlqk_exact(n, adj):
    qks = find_all_qks(n, adj)
    covs = [closed_out_mask(adj, q) for q in qks]
    M = [[Fraction(1) if ((covs[i] >> v) & 1) else Fraction(0) for v in range(n)] for i in range(len(qks))]
    v, mu, w = solve_zero_sum_game_exact(M)
    return v, mu, w, qks


def build_qk_game(n, adj, qks, kind):
    """Build m x m skew-symmetric payoff matrix A(Q1, Q2) on Q(H) x Q(H)."""
    m = len(qks)
    covs = [closed_out_mask(adj, q) for q in qks]
    sizes = [q.bit_count() for q in qks]
    A = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if i == j:
                continue
            if kind == "G1":
                f12 = 1 if (qks[j] & ~covs[i]) == 0 else 0
                f21 = 1 if (qks[i] & ~covs[j]) == 0 else 0
                A[i][j] = Fraction(f12 - f21)
            elif kind == "G2":
                f12 = (qks[j] & covs[i]).bit_count()
                f21 = (qks[i] & covs[j]).bit_count()
                A[i][j] = Fraction(f12 - f21)
            elif kind == "G3":
                f12 = Fraction((qks[j] & covs[i]).bit_count(), sizes[j])
                f21 = Fraction((qks[i] & covs[j]).bit_count(), sizes[i])
                A[i][j] = f12 - f21
            elif kind == "G4":
                A[i][j] = Fraction(covs[i].bit_count() - covs[j].bit_count())
            elif kind == "G5":
                f12 = 1 if (qks[j] & covs[i]) != 0 else 0
                f21 = 1 if (qks[i] & covs[j]) != 0 else 0
                A[i][j] = Fraction(f12 - f21)
            else:
                raise ValueError(kind)
    return A


def max_wlqk_over_skew_opt(n, adj, qks, A):
    v_game, pi, _ = solve_zero_sum_game_exact(A)
    assert v_game == 0
    covs = [closed_out_mask(adj, q) for q in qks]
    min_cov = min(
        sum(pi[i] for i in range(len(qks)) if (covs[i] >> v) & 1)
        for v in range(n)
    )
    return min_cov, pi


def max_wlqk_over_all_skew_opt(n, adj, qks, A):
    """
    Exact rational LP:
      max t s.t. pi in Delta_m, pi^T A >= 0, pi^T C >= t * 1.
    Returns (t_star, pi_star, (w_star, z_star)) with strong duality verified.
    """
    m = len(qks)
    covs = [closed_out_mask(adj, q) for q in qks]
    k = n + m
    ncols = k + m + 1
    T = [[Fraction(0)] * ncols for _ in range(m + 1)]
    for i in range(m):
        for v in range(n):
            T[i][v] = Fraction(1) if ((covs[i] >> v) & 1) else Fraction(0)
        for j in range(m):
            T[i][n + j] = Fraction(A[i][j])
        T[i][k + i] = Fraction(1)
        T[i][k + m] = Fraction(1)
    for v in range(n):
        T[m][v] = Fraction(-1)
    basis = [k + i for i in range(m)]
    while True:
        enter = -1
        for col in range(k + m):
            if T[m][col] < 0:
                enter = col
                break
        if enter == -1:
            break
        leave = -1
        best_r = None
        for i in range(m):
            if T[i][enter] > 0:
                r = T[i][k + m] / T[i][enter]
                if best_r is None or r < best_r or (r == best_r and basis[i] < basis[leave]):
                    best_r = r
                    leave = i
        if leave == -1:
            return Fraction(0), None, None
        piv = T[leave][enter]
        for col in range(ncols):
            T[leave][col] /= piv
        for i in range(m + 1):
            if i != leave and T[i][enter] != 0:
                fac = T[i][enter]
                for col in range(ncols):
                    T[i][col] -= fac * T[leave][col]
        basis[leave] = enter
    opt_z = T[m][k + m]
    t_star = Fraction(1) / opt_z
    pi = [T[m][k + i] * t_star for i in range(m)]
    sol_vars = [Fraction(0)] * k
    for i in range(m):
        if basis[i] < k:
            sol_vars[basis[i]] = T[i][k + m]
    w = [sol_vars[v] * t_star for v in range(n)]
    z = [sol_vars[n + j] * t_star for j in range(m)]
    assert sum(pi) == 1 and all(x >= 0 for x in pi)
    for j in range(m):
        assert sum(pi[i] * A[i][j] for i in range(m)) >= 0
    for v in range(n):
        assert sum(pi[i] for i in range(m) if (covs[i] >> v) & 1) >= t_star
    assert sum(w) == 1 and all(x >= 0 for x in w) and all(x >= 0 for x in z)
    for i in range(m):
        lhs = sum(w[v] for v in range(n) if (covs[i] >> v) & 1) + sum(A[i][j] * z[j] for j in range(m))
        assert lhs <= t_star
    return t_star, pi, (w, z)
