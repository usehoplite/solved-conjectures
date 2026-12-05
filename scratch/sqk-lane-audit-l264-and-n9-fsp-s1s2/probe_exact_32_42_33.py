import random
from fractions import Fraction
from probe_Htilde import get_Htilde_qks, is_Htilde_valid_sc
from probe_targets import get_qks, is_sc, solve_wlqk_lp, gen_oriented_sc_alpha2

def solve_wlqk_with_u_in_U(n_H, B, M, qks):
    """
    Maximize t (i.e. minimize z = 1/t) over dual weights w >= 0 with:
      sum w = 1,
      w(u*) + w(M) <= 1/2   (necessary condition from u* in U: w(A) + w(B) >= 1/2!)
      w(N^+[Q]) <= z for all Q in qks.
    Equivalently, y_v = w_v / z >= 0:
      maximize sum_v y_v
      s.t.  sum_{v in cov_j} y_v <= 1  for all j
            2 * (y_0 + sum_{m in M} y_m) - sum_v y_v <= 0
            i.e. y_0 + sum_{m in M} y_m - sum_{b in B} y_b - y_{a*} <= 0!
    """
    n_tot = n_H + 1  # last vertex is a*
    covs = sorted(set(c for _, c in qks))
    m = len(covs)
    # Check if every vertex in B u {a*} is in some cov? Even if not, simplex handles it!
    # Wait: with the extra constraint (y_0 + sum_M y_m - sum_B y_b - y_{a*} <= 0), y=0 is STILL feasible!
    rows = m + 1
    cols = n_tot + rows
    tab = [[Fraction(0)] * (cols + 1) for _ in range(rows + 1)]
    for i, c in enumerate(covs):
        for v in range(n_tot):
            if (c >> v) & 1:
                tab[i][v] = Fraction(1)
        tab[i][n_tot + i] = Fraction(1)
        tab[i][cols] = Fraction(1)
    # Last constraint: y_0 + sum_M y_m - sum_B y_b - y_{a*} + s_m = 0
    tab[m][0] = Fraction(1)
    for mv in M:
        tab[m][mv] = Fraction(1)
    for bv in B:
        tab[m][bv] = Fraction(-1)
    tab[m][n_H] = Fraction(-1)
    tab[m][n_tot + m] = Fraction(1)
    tab[m][cols] = Fraction(0)

    for v in range(n_tot):
        tab[rows][v] = Fraction(-1)
    basis = [n_tot + i for i in range(rows)]

    for _ in range(5000):
        piv_c = -1
        for c in range(cols):
            if tab[rows][c] < 0:
                piv_c = c
                break
        if piv_c == -1:
            break
        piv_r = -1
        best_ratio = None
        for r in range(rows):
            a = tab[r][piv_c]
            if a > 0:
                ratio = tab[r][cols] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[piv_r]):
                    best_ratio = ratio
                    piv_r = r
        if piv_r == -1:
            return Fraction(0), []  # unbounded => t_opt = 0
        pv = tab[piv_r][piv_c]
        row_p = [x / pv for x in tab[piv_r]]
        tab[piv_r] = row_p
        for r in range(rows + 1):
            if r != piv_r and tab[r][piv_c] != 0:
                fac = tab[r][piv_c]
                tab[r] = [tab[r][j] - fac * row_p[j] for j in range(cols + 1)]
        basis[piv_r] = piv_c

    obj = tab[rows][cols]
    if obj == 0:
        return Fraction(1), []
    y = [Fraction(0)] * n_tot
    for r in range(rows):
        if basis[r] < n_tot:
            y[basis[r]] = tab[r][cols]
    t_opt = Fraction(1) / obj
    w = [yv * t_opt for yv in y]
    return t_opt, w

def test_u_in_U_Htilde(n_B, n_M, min_indeg=2, trials=600):
    rng = random.Random(9000 + n_B * 100 + n_M * 10 + min_indeg)
    n_H = 1 + n_B + n_M
    B = list(range(1, 1 + n_B))
    M = list(range(1 + n_B, n_H))
    min_t = Fraction(1)
    fails = 0
    worst = None
    tested = 0
    for _ in range(trials):
        adj_H = [0] * n_H
        for m in M:
            adj_H[m] |= 1
        for i in range(n_B):
            for j in range(i + 1, n_B):
                if rng.random() < 0.5:
                    adj_H[B[i]] |= (1 << B[j])
                else:
                    adj_H[B[j]] |= (1 << B[i])
        # Require no source in B
        B_mask = sum(1 << b for b in B)
        if any(((1 << b) | (adj_H[b] & B_mask)) == B_mask for b in B):
            continue
        g = [0] * n_H
        for b in B:
            g[0] |= (1 << b)
            g[b] |= 1
        pairs = [(u, v) for u in range(1, n_H) for v in range(u + 1, n_H) if not (u in B and v in B)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if (g[u] & g[v]) == 0 and rng.random() < 0.25:
                g[u] |= (1 << v)
                g[v] |= (1 << u)
            else:
                if rng.random() < 0.5:
                    adj_H[u] |= (1 << v)
                else:
                    adj_H[v] |= (1 << u)
        a_to_M = 0
        for m in M:
            if rng.random() < 0.25:
                a_to_M |= (1 << m)
        if not is_Htilde_valid_sc(n_B, n_M, adj_H, a_to_M, min_indeg=min_indeg):
            continue
        qks = get_Htilde_qks(n_B, n_M, adj_H, a_to_M)
        t_opt, w = solve_wlqk_with_u_in_U(n_H, B, M, qks)
        tested += 1
        if t_opt < min_t:
            min_t = t_opt
            worst = (adj_H, a_to_M, t_opt, w)
        if t_opt < Fraction(1, 2):
            fails += 1
    print(f"u* in U H_tilde (|B|={n_B}, |M-|={n_M}, d->={min_indeg}): tested={tested}, min_t={min_t}, fails={fails}")
    if fails > 0 and worst is not None:
        adj_H, a_to_M, t_opt, w = worst
        print(f"  WORST: t={t_opt}, a_to_M={bin(a_to_M)}, adj_H={adj_H}, w={[str(x) for x in w]}")

for (n_B, n_M, dmin) in [(3, 2, 2), (4, 2, 2), (5, 2, 2), (3, 3, 2), (4, 3, 2)]:
    test_u_in_U_Htilde(n_B, n_M, min_indeg=dmin, trials=800)
