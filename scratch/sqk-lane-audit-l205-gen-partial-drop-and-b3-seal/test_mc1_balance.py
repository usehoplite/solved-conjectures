from fractions import Fraction
from probe_mc1_mc2 import all_qks, exact_lp_max_min_cov

def exact_lp_vstar_half_jss(n, adj, vstar):
    # Maximize t s.t.
    #   sum_j x_j * 1[v in N^+[Q_j]] >= t   for all v != vstar
    #   sum_j x_j * 1[vstar in Q_j] <= 1/2
    #   sum_j x_j <= 1, x_j >= 0
    qks = all_qks(n, adj)
    target = [v for v in range(n) if v != vstar]
    m = len(target)
    k = len(qks)
    cov = []
    for q in qks:
        c = q
        tmp = q
        while tmp:
            u = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            c |= adj[u]
        cov.append(c)
    nv = k + 1
    nr = m + 2
    nc = nv + nr + 1
    tab = [[Fraction(0)] * nc for _ in range(nr + 1)]
    for i, v in enumerate(target):
        for j in range(k):
            if (cov[j] >> v) & 1:
                tab[i][j] = Fraction(-1)
        tab[i][k] = Fraction(1)
        tab[i][nv + i] = Fraction(1)
    # Row m: sum_j x_j * 1[vstar in Q_j] + s_m = 1/2
    for j in range(k):
        if (qks[j] >> vstar) & 1:
            tab[m][j] = Fraction(1)
    tab[m][nv + m] = Fraction(1)
    tab[m][nc - 1] = Fraction(1, 2)
    # Row m+1: sum_j x_j + s_{m+1} = 1
    for j in range(k):
        tab[m + 1][j] = Fraction(1)
    tab[m + 1][nv + m + 1] = Fraction(1)
    tab[m + 1][nc - 1] = Fraction(1)
    # Objective: maximize t
    tab[nr][k] = Fraction(-1)

    basis = [nv + i for i in range(nr)]
    for _ in range(10000):
        enter = -1
        for c in range(nc - 1):
            if tab[nr][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(nr):
            if tab[r][enter] > 0:
                ratio = tab[r][nc - 1] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            return Fraction(1)
        piv = tab[leave][enter]
        for c in range(nc):
            tab[leave][c] /= piv
        for r in range(nr + 1):
            if r == leave:
                continue
            f = tab[r][enter]
            if f != 0:
                for c in range(nc):
                    tab[r][c] -= f * tab[leave][c]
        basis[leave] = enter
    return tab[nr][nc - 1]

witnesses = [
    [64, 4, 224, 231, 15, 83, 146, 51],
    [224, 228, 160, 67, 15, 148, 52, 80],
    [32, 228, 192, 231, 15, 148, 49, 81],
    [224, 100, 32, 227, 15, 82, 148, 54],
    [224, 100, 0, 231, 15, 84, 148, 54],
]
for idx, adj in enumerate(witnesses):
    n = 8
    vstar = 3
    qks_no3 = [q for q in all_qks(n, adj) if not ((q >> vstar) & 1)]
    t_full_no3 = exact_lp_max_min_cov(n, adj, qks_no3, [v for v in range(n) if v != vstar])
    t_pprime_no3 = exact_lp_max_min_cov(n, adj, qks_no3, [v for v in range(n) if v not in (0, vstar)])
    t_half_jss = exact_lp_vstar_half_jss(n, adj, vstar)
    print(f"Witness #{idx}: no-v* StrongSim(V\\v*)={t_full_no3}, no-v* StrongSim(P')={t_pprime_no3}, Pr[v* in Q]<=1/2 JSS={t_half_jss}")
