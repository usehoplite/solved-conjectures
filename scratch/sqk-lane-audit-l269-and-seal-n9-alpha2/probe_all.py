from fractions import Fraction
import itertools
import random
from explore import all_qks, exact_wlqk_lp

def exact_lp_with_constraint(n, qks, extra_le_rows):
    cov_map = {}
    for q, cov1 in qks:
        if cov1 not in cov_map:
            cov_map[cov1] = q
    covs = list(cov_map.keys())
    m1 = len(covs)
    m2 = len(extra_le_rows)
    m = m1 + m2
    ncols = n + m + 1
    tab = []
    for j, cov1 in enumerate(covs):
        row = [Fraction(1) if ((cov1 >> i) & 1) else Fraction(0) for i in range(n)]
        row.extend([Fraction(0)] * m)
        row[n + j] = Fraction(1)
        row.append(Fraction(1))
        tab.append(row)
    for k, (coeffs, rhs) in enumerate(extra_le_rows):
        row = [Fraction(coeffs[i]) - Fraction(rhs) for i in range(n)]
        row.extend([Fraction(0)] * m)
        row[n + m1 + k] = Fraction(1)
        row.append(Fraction(0))
        tab.append(row)
    obj = [Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)]
    tab.append(obj)
    basis = [n + j for j in range(m)]

    steps = 0
    while True:
        steps += 1
        if steps > 10000:
            raise RuntimeError("Simplex cycle")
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
        if leave == -1:
            return Fraction(0), [], None
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                factor = tab[r][enter]
                tab[r] = [tab[r][c] - factor * tab[leave][c] for c in range(ncols)]
        basis[leave] = enter

    opt_sum_y = tab[m][ncols - 1]
    if opt_sum_y == 0:
        return Fraction(1), [], None
    t_star = Fraction(1) / opt_sum_y
    w_raw = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            w_raw[basis[r]] = tab[r][ncols - 1]
    w_norm = [x / opt_sum_y for x in w_raw]
    mu = [(cov_map[covs[j]], covs[j], tab[m][n + j] * t_star) for j in range(m1) if tab[m][n + j] > 0]
    lam = [tab[m][n + m1 + k] * t_star for k in range(m2)]
    return t_star, mu, (w_norm, lam)

def check_barrier():
    n = 8
    adj = [0]*n
    def add(u, v): adj[u] |= (1 << v)
    add(0, 1)
    for m in (5, 6, 7):
        add(m, 0)
        add(1, m)
    add(2, 3); add(3, 4); add(4, 2)
    add(5, 6); add(6, 7); add(7, 5)
    for m in (5, 6, 7):
        for b in (2, 3, 4):
            add(m, b)
    qks = all_qks(n, adj)
    qks_0 = [(q, c) for (q, c) in qks if not ((q >> 1) & 1)]

    t0, mu0, w0 = exact_wlqk_lp(n, qks_0)
    print(f"Unconstrained H_tilde(3,3): t = {t0}, w = {[str(x) for x in w0]}")

    c_M = [0, 0, 0, 0, 0, 1, 1, 1]
    t1, mu1, (w1, lam1) = exact_lp_with_constraint(n, qks_0, [(c_M, Fraction(1, 2))])
    print(f"Under w(M^-) <= 1/2:        t = {t1}, w = {[str(x) for x in w1]}, lam = {[str(x) for x in lam1]}")

    c_BM = [0, 0, Fraction(1,2), Fraction(1,2), Fraction(1,2), 1, 1, 1]
    t2, mu2, (w2, lam2) = exact_lp_with_constraint(n, qks_0, [(c_BM, Fraction(1, 2))])
    print(f"Under w_u+w_a+w_B/2 >= 1/2: t = {t2}, w = {[str(x) for x in w2]}, lam = {[str(x) for x in lam2]}")

def check_323_random_and_adversarial():
    rng = random.Random(271)
    min_t = Fraction(1)
    min_info = None
    tested = 0
    for trial in range(1000):
        n = 9
        adj = [0]*n
        def add(u, v): adj[u] |= (1 << v)
        add(0, 1); add(0, 2)
        for m in (6, 7, 8):
            add(m, 0)
        add(3, 4); add(4, 5); add(5, 3)
        add(6, 7); add(7, 8); add(8, 6)

        for m in (6, 7, 8):
            for b in (3, 4, 5):
                if trial < 250:
                    add(m, b)
                else:
                    r = rng.randrange(3)
                    if r == 0: add(m, b)
                    elif r == 1: add(b, m)

        r_a = rng.randrange(3)
        if r_a == 0: add(1, 2)
        elif r_a == 1: add(2, 1)

        for a in (1, 2):
            for x in (3, 4, 5, 6, 7, 8):
                r = rng.randrange(3)
                if r == 0: add(a, x)
                elif r == 1: add(x, a)

        undir = [0]*n
        for u in range(n):
            for v in range(n):
                if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                    undir[u] |= (1 << v)
        alpha_ok = True
        for i in range(n):
            for j in range(i+1, n):
                if (undir[i] >> j) & 1:
                    continue
                for k in range(j+1, n):
                    if not ((undir[i] >> k) & 1) and not ((undir[j] >> k) & 1):
                        alpha_ok = False
                        break
                if not alpha_ok:
                    break
            if not alpha_ok:
                break
        if not alpha_ok:
            continue

        if any(bin(adj[u]).count("1") < 2 for u in range(n)):
            continue
        indeg = [sum((adj[u] >> v) & 1 for u in range(n)) for v in range(n)]
        if any(d < 2 for d in indeg):
            continue

        qks = all_qks(n, adj)
        t, mu, w = exact_wlqk_lp(n, qks)
        tested += 1
        if t < min_t:
            min_t = t
            min_info = (trial, t, len(qks), adj, w)

    print(f"Tested {tested} valid (3,2,3) C3-C3 oriented alpha<=2 delta+- >= 2 digraphs; min t_WLQK = {min_t}")
    if min_info:
        print(f"  Worst trial={min_info[0]}, t={min_info[1]}, #QKs={min_info[2]}, dual={[str(x) for x in min_info[4]]}")

if __name__ == "__main__":
    check_barrier()
    check_323_random_and_adversarial()
