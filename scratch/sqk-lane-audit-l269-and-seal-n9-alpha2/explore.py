from fractions import Fraction
import itertools
import random

def all_qks(n, adj):
    """Return list of (bitmask, cov1_bitmask) of all independent quasi-kernels."""
    nplus = [adj[u] | (1 << u) for u in range(n)]
    full = (1 << n) - 1
    indep = [0]
    for u in range(n):
        nb = adj[u]
        for v in range(n):
            if (adj[v] >> u) & 1:
                nb |= (1 << v)
        new_indep = []
        for s in indep:
            if (s & nb) == 0:
                new_indep.append(s | (1 << u))
        indep.extend(new_indep)
    qks = []
    for s in indep:
        if s == 0:
            continue
        cov1 = 0
        tmp = s
        while tmp:
            b = tmp & -tmp
            u = b.bit_length() - 1
            cov1 |= nplus[u]
            tmp ^= b
        cov2 = cov1
        tmp = cov1
        while tmp:
            b = tmp & -tmp
            u = b.bit_length() - 1
            cov2 |= nplus[u]
            tmp ^= b
        if cov2 == full:
            qks.append((s, cov1))
    return qks

def exact_wlqk_lp(n, qks):
    cov_map = {}
    for q, cov1 in qks:
        if cov1 not in cov_map:
            cov_map[cov1] = q
    covs = list(cov_map.keys())
    m = len(covs)
    union_cov = 0
    for c in covs:
        union_cov |= c
    if union_cov != (1 << n) - 1:
        for v in range(n):
            if not ((union_cov >> v) & 1):
                w = [Fraction(0)] * n
                w[v] = Fraction(1)
                return Fraction(0), [], w

    ncols = n + m + 1
    tab = []
    for j, cov1 in enumerate(covs):
        row = [Fraction(1) if ((cov1 >> i) & 1) else Fraction(0) for i in range(n)]
        row.extend([Fraction(0)] * m)
        row[n + j] = Fraction(1)
        row.append(Fraction(1))
        tab.append(row)
    obj = [Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)]
    tab.append(obj)
    basis = [n + j for j in range(m)]

    while True:
        enter = -1
        for col in range(n + m):
            if tab[m][col] < 0:
                enter = col
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            a = tab[r][enter]
            if a > 0:
                ratio = tab[r][ncols - 1] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                factor = tab[r][enter]
                tab[r] = [tab[r][c] - factor * tab[leave][c] for c in range(ncols)]
        basis[leave] = enter

    opt_sum_w = tab[m][ncols - 1]
    t_star = Fraction(1) / opt_sum_w
    mu = [(cov_map[covs[j]], covs[j], tab[m][n + j] * t_star) for j in range(m) if tab[m][n + j] > 0]
    w_raw = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            w_raw[basis[r]] = tab[r][ncols - 1]
    w_norm = [x / opt_sum_w for x in w_raw]
    return t_star, mu, w_norm

def test_11_24_barrier():
    # H_tilde(3, 3): vertices 0=u*, 1=a*, 2,3,4=B (C_3), 5,6,7=M^- (C_3)
    n = 8
    adj = [0] * n
    def add(u, v):
        adj[u] |= (1 << v)
    add(0, 1) # u* -> a*
    for m in (5, 6, 7):
        add(m, 0) # M^- -> u*
        add(1, m) # a* -> M^-
    add(2, 3); add(3, 4); add(4, 2)
    add(5, 6); add(6, 7); add(7, 5)
    for m in (5, 6, 7):
        for b in (2, 3, 4):
            add(m, b)
    qks = all_qks(n, adj)
    qks_0 = [(q, cov1) for (q, cov1) in qks if not ((q >> 1) & 1)]
    val, mu, dual = exact_wlqk_lp(n, qks_0)
    print(f"Barrier H_tilde(3,3) Q_0: val = {val} (expected 11/24), num Q_0 = {len(qks_0)}")
    for q, cov1 in qks_0:
        verts = [v for v in range(n) if (q >> v) & 1]
        cverts = [v for v in range(n) if (cov1 >> v) & 1]
        print(f"  QK {verts} covers {cverts}")
    print("  Dual weights:", [str(d) for d in dual])

    # Expand a* into A = {1, 8}
    n2 = 9
    adj2 = [0] * n2
    def add2(u, v):
        adj2[u] |= (1 << v)
    add2(0, 1); add2(0, 8)
    add2(1, 8)
    for m in (5, 6, 7):
        add2(m, 0)
        add2(1, m)
        add2(8, m)
    add2(2, 3); add2(3, 4); add2(4, 2)
    add2(5, 6); add2(6, 7); add2(7, 5)
    for m in (5, 6, 7):
        for b in (2, 3, 4):
            add2(m, b)
    for b in (2, 3, 4):
        add2(b, 1); add2(b, 8)
    qks2 = all_qks(n2, adj2)
    val2, mu2, dual2 = exact_wlqk_lp(n2, qks2)
    print(f"Expanded barrier D (B->A, a->M^-): val = {val2}, num QKs = {len(qks2)}")
    for q, cov1, p in mu2:
        verts = [v for v in range(n2) if (q >> v) & 1]
        cverts = [v for v in range(n2) if (cov1 >> v) & 1]
        print(f"  mu={p} QK {verts} covers {cverts}")

if __name__ == "__main__":
    test_11_24_barrier()
