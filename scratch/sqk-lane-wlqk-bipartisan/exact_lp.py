from fractions import Fraction
from typing import List, Tuple, Optional


def solve_max_min_game(A: List[List[Fraction]]) -> Tuple[Fraction, List[Fraction], List[Fraction]]:
    """
    Exact Fraction LP solver for the zero-sum game:
      max_{x in Delta_m} min_{j in 0..n-1} sum_i x_i A[i][j]
    = min_{y in Delta_n} max_{i in 0..m-1} sum_j A[i][j] y_j.

    Returns (val, x_opt, y_opt) verified by exact strong duality.
    """
    m = len(A)
    assert m > 0
    n = len(A[0])
    assert n > 0

    min_a = min(A[i][j] for i in range(m) for j in range(n))
    shift = Fraction(1) - min_a if min_a <= 0 else Fraction(0)
    B = [[A[i][j] + shift for j in range(n)] for i in range(m)]

    ncols = n + m
    tab = [[Fraction(0)] * (ncols + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(n):
            tab[i][j] = B[i][j]
        tab[i][n + i] = Fraction(1)
        tab[i][ncols] = Fraction(1)
    for j in range(n):
        tab[m][j] = Fraction(-1)

    basis = [n + i for i in range(m)]

    while True:
        enter = -1
        for c in range(ncols):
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
                ratio = tab[r][ncols] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded LP"

        piv = tab[leave][enter]
        row_l = tab[leave]
        for c in range(ncols + 1):
            row_l[c] /= piv
        for r in range(m + 1):
            if r == leave:
                continue
            factor = tab[r][enter]
            if factor != 0:
                row_r = tab[r]
                for c in range(ncols + 1):
                    row_r[c] -= factor * row_l[c]
        basis[leave] = enter

    v = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            v[basis[r]] = tab[r][ncols]
    u = [tab[m][n + i] for i in range(m)]

    sum_v = sum(v)
    sum_u = sum(u)
    assert sum_v == sum_u and sum_v > 0, f"Duality mismatch: {sum_v} vs {sum_u}"

    x_opt = [ui / sum_u for ui in u]
    y_opt = [vj / sum_v for vj in v]
    val = Fraction(1) / sum_v - shift

    assert sum(x_opt) == 1 and all(xi >= 0 for xi in x_opt)
    assert sum(y_opt) == 1 and all(yj >= 0 for yj in y_opt)
    min_col = min(sum(x_opt[i] * A[i][j] for i in range(m)) for j in range(n))
    max_row = max(sum(A[i][j] * y_opt[j] for j in range(n)) for i in range(m))
    assert min_col == val and max_row == val, f"Strong duality failed: {min_col}, {val}, {max_row}"
    return val, x_opt, y_opt


def out_closed(n: int, adj: List[int], S_mask: int) -> int:
    res = S_mask
    m = S_mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= adj[u]
        m ^= lsb
    return res


def out_two_closed(n: int, adj: List[int], S_mask: int) -> int:
    n1 = out_closed(n, adj, S_mask)
    return out_closed(n, adj, n1)


def in_mask(n: int, adj: List[int], v: int) -> int:
    res = 0
    for u in range(n):
        if (adj[u] >> v) & 1:
            res |= (1 << u)
    return res


def is_independent(n: int, adj: List[int], mask: int) -> bool:
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lsb
    return True


def enumerate_qks(n: int, adj: List[int], subset_mask: Optional[int] = None) -> List[int]:
    if subset_mask is None:
        subset_mask = (1 << n) - 1
    verts = [v for v in range(n) if (subset_mask >> v) & 1]
    k = len(verts)
    sub_adj = [adj[v] & subset_mask for v in range(n)]
    conflict = [0] * n
    for u in verts:
        c = sub_adj[u]
        for v in verts:
            if (sub_adj[v] >> u) & 1:
                c |= (1 << v)
        conflict[u] = c

    qks: List[int] = []

    def dfs(idx: int, cur_mask: int, forbidden: int):
        if idx == k:
            n1 = cur_mask
            m = cur_mask
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                n1 |= sub_adj[u]
                m ^= lsb
            n2 = n1
            m = n1
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                n2 |= sub_adj[u]
                m ^= lsb
            if n2 == subset_mask:
                qks.append(cur_mask)
            return
        v = verts[idx]
        dfs(idx + 1, cur_mask, forbidden)
        if not ((forbidden >> v) & 1):
            dfs(idx + 1, cur_mask | (1 << v), forbidden | conflict[v])

    dfs(0, 0, 0)
    return qks


def cl_lift(n: int, adj: List[int], S_mask: int, Qp_mask: int) -> int:
    blocked = 0
    m = Qp_mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        blocked |= adj[u]
        m ^= lsb
    return Qp_mask | (S_mask & ~blocked)


def compute_val_wlqk(n: int, adj: List[int], qk_list: Optional[List[int]] = None):
    if qk_list is None:
        qk_list = enumerate_qks(n, adj)
    A = []
    for Q in qk_list:
        dom = out_closed(n, adj, Q)
        row = [Fraction(1) if ((dom >> v) & 1) else Fraction(0) for v in range(n)]
        A.append(row)
    val, mu, w = solve_max_min_game(A)
    return val, mu, w, qk_list


def compute_val_fsqk(n: int, adj: List[int], qk_list: Optional[List[int]] = None):
    if qk_list is None:
        qk_list = enumerate_qks(n, adj)
    A = []
    for Q in qk_list:
        row = [Fraction(0) if ((Q >> v) & 1) else Fraction(1) for v in range(n)]
        A.append(row)
    val_not, mu, w = solve_max_min_game(A)
    return Fraction(1) - val_not, mu, w, qk_list


def compute_bipartisan(n: int, adj: List[int]) -> List[Fraction]:
    A = []
    for u in range(n):
        row = []
        for v in range(n):
            uv = 1 if ((adj[u] >> v) & 1) else 0
            vu = 1 if ((adj[v] >> u) & 1) else 0
            row.append(Fraction(uv - vu))
        A.append(row)
    val, p, _ = solve_max_min_game(A)
    assert val == 0
    return p


def build_circulant(n: int, shifts: List[int]) -> List[int]:
    adj = [0] * n
    for u in range(n):
        for s in shifts:
            v = (u + s) % n
            if v != u:
                adj[u] |= (1 << v)
    return adj


def build_paley(p: int) -> List[int]:
    qr = set((x * x) % p for x in range(1, p))
    return build_circulant(p, sorted(qr))


def build_blowup(n0: int, adj0: List[int], sizes: List[int]) -> Tuple[int, List[int], List[int]]:
    offsets = []
    tot = 0
    for m in sizes:
        offsets.append(tot)
        tot += m
    adj = [0] * tot
    group_of = []
    for i, m in enumerate(sizes):
        assert m % 2 == 1
        off = offsets[i]
        for a in range(m):
            group_of.append(i)
            for s in range(1, (m - 1) // 2 + 1):
                b = (a + s) % m
                adj[off + a] |= (1 << (off + b))
    for i in range(n0):
        for j in range(n0):
            if (adj0[i] >> j) & 1:
                for a in range(sizes[i]):
                    u = offsets[i] + a
                    for b in range(sizes[j]):
                        v = offsets[j] + b
                        adj[u] |= (1 << v)
    return tot, adj, group_of
