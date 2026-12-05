from fractions import Fraction
from itertools import product, permutations

def solve_wlqk_lp(n_tot, covs):
    m = len(covs)
    rows = m
    cols = n_tot + m
    tab = [[Fraction(0)] * (cols + 1) for _ in range(rows + 1)]
    for i, c in enumerate(covs):
        for v in range(n_tot):
            if (c >> v) & 1:
                tab[i][v] = Fraction(1)
        tab[i][n_tot + i] = Fraction(1)
        tab[i][cols] = Fraction(1)
    for v in range(n_tot):
        tab[rows][v] = Fraction(-1)
    basis = [n_tot + i for i in range(rows)]
    while True:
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
            return Fraction(0)
        pv = tab[piv_r][piv_c]
        row_p = [x / pv for x in tab[piv_r]]
        tab[piv_r] = row_p
        for r in range(rows + 1):
            if r != piv_r and tab[r][piv_c] != 0:
                fac = tab[r][piv_c]
                tab[r] = [tab[r][j] - fac * row_p[j] for j in range(cols + 1)]
        basis[piv_r] = piv_c
    obj = tab[rows][cols]
    return Fraction(1) / obj if obj > 0 else Fraction(1)

def solve_wlqk_with_u_in_U(n_H, B, M, covs):
    n_tot = n_H + 1
    m = len(covs)
    rows = m + 1
    cols = n_tot + rows
    tab = [[Fraction(0)] * (cols + 1) for _ in range(rows + 1)]
    for i, c in enumerate(covs):
        for v in range(n_tot):
            if (c >> v) & 1:
                tab[i][v] = Fraction(1)
        tab[i][n_tot + i] = Fraction(1)
        tab[i][cols] = Fraction(1)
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
            return Fraction(0)
        pv = tab[piv_r][piv_c]
        row_p = [x / pv for x in tab[piv_r]]
        tab[piv_r] = row_p
        for r in range(rows + 1):
            if r != piv_r and tab[r][piv_c] != 0:
                fac = tab[r][piv_c]
                tab[r] = [tab[r][j] - fac * row_p[j] for j in range(cols + 1)]
        basis[piv_r] = piv_c
    obj = tab[rows][cols]
    return Fraction(1) / obj if obj > 0 else Fraction(1)

def get_Htilde_covs(n_B, n_M, adj_H, a_to_M_mask):
    n_H = 1 + n_B + n_M
    a_idx = n_H
    n_tot = n_H + 1
    full = (1 << n_tot) - 1
    adj = list(adj_H) + [0]
    adj[0] |= (1 << a_idx)
    adj[a_idx] = a_to_M_mask
    undir = [0] * n_H
    for u in range(n_H):
        for v in range(n_H):
            if ((adj_H[u] >> v) & 1) or ((adj_H[v] >> u) & 1):
                undir[u] |= (1 << v)
    covs = set()
    # alpha <= 2 so Q has size 1 or 2!
    for u in range(n_H):
        c1 = (1 << u) | adj[u]
        c2 = c1
        m = c1
        while m:
            lb = m & -m
            c2 |= adj[lb.bit_length() - 1]
            m ^= lb
        if c2 == full:
            covs.add(c1)
        for v in range(u + 1, n_H):
            if not ((undir[u] >> v) & 1):
                c1 = (1 << u) | (1 << v) | adj[u] | adj[v]
                c2 = c1
                m = c1
                while m:
                    lb = m & -m
                    c2 |= adj[lb.bit_length() - 1]
                    m ^= lb
                if c2 == full:
                    covs.add(c1)
    return sorted(covs)

def fast_check_half(n_tot, covs):
    full = (1 << n_tot) - 1
    u = 0
    for c in covs:
        u |= c
    if u != full:
        return False, Fraction(0)
    m = len(covs)
    for i in range(m):
        if covs[i] == full:
            return True, Fraction(1)
    for i in range(m):
        ci = covs[i]
        for j in range(i + 1, m):
            if (ci | covs[j]) == full:
                return True, Fraction(1, 2)
    t_opt = solve_wlqk_lp(n_tot, covs)
    return (t_opt >= Fraction(1, 2)), t_opt

def all_5_tournaments_noniso():
    """Enumerate all 12 non-isomorphic 5-tournaments (all of them, with or without source!)."""
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    seen = set()
    reps = []
    perms = list(permutations(range(5)))
    for bits in range(1 << 10):
        adj = [0] * 5
        for k, (i, j) in enumerate(pairs):
            if (bits >> k) & 1:
                adj[i] |= (1 << j)
            else:
                adj[j] |= (1 << i)
        # Canonical form
        best = None
        for p in perms:
            code = 0
            bit = 0
            for i in range(5):
                for j in range(i + 1, 5):
                    if (adj[p[i]] >> p[j]) & 1:
                        code |= (1 << bit)
                    bit += 1
            if best is None or code < best:
                best = code
        if best not in seen:
            seen.add(best)
            reps.append(adj)
    return reps

def exhaustive_5_1():
    reps = all_5_tournaments_noniso()
    print(f"Found {len(reps)} non-isomorphic 5-tournaments.")
    total = 0
    fails = 0
    n_H = 7  # 0=u*, 1..5=B, 6=m, 7=a*
    for t_idx, t_adj in enumerate(reps):
        for rels in product([0, 1, 2], repeat=5):  # 0: b->m, 1: m->b, 2: b~m
            adj_H = [0] * n_H
            for i in range(5):
                for j in range(5):
                    if (t_adj[i] >> j) & 1:
                        adj_H[1 + i] |= (1 << (1 + j))
            adj_H[6] |= 1  # m -> u*
            has_bm = False
            for i, r in enumerate(rels):
                if r == 0:
                    adj_H[1 + i] |= (1 << 6)
                    has_bm = True
                elif r == 1:
                    adj_H[6] |= (1 << (1 + i))
            # Worst case for a_to_M: 0 if has_bm else (1 << 6)! (Adding a*->m only adds QKs!)
            a_to_M = 0 if has_bm else (1 << 6)
            total += 1
            covs = get_Htilde_covs(5, 1, adj_H, a_to_M)
            ok, t_val = fast_check_half(8, covs)
            if not ok:
                fails += 1
                print(f"  FAIL (5,1): t_idx={t_idx}, rels={rels}, t={t_val}")
    print(f"EXHAUSTIVE (5, 1) ALL 12 5-tournaments (worst-case a_to_M): total={total}, fails={fails}")

def exhaustive_3_3():
    """Exhaustively check ALL (|B|=3, |M-|=3) with B=C3, delta^-(M-) >= 2, and u* in U!
    All 6 non-isomorphic oriented 3-vertex digraphs with alpha <= 2 on M = {4, 5, 6}:
    """
    M_types = [
        ("C3",      [(4,5),(5,6),(6,4)]),
        ("T3",      [(4,5),(4,6),(5,6)]),
        ("P3",      [(4,5),(5,6)]),        # 4~6
        ("OutStar", [(4,5),(4,6)]),        # 5~6
        ("InStar",  [(4,6),(5,6)]),        # 4~5
        ("K2+v",    [(4,5)]),              # 4~6, 5~6
    ]
    B = [1, 2, 3]
    M = [4, 5, 6]
    n_H = 7  # 0=u*, 1..3=B, 4..6=M, 7=a*
    # Precompute C3 orbits of 9-tuples bm_rels (b1,b2,b3 x m4,m5,m6) to cut 3x!
    orbits = []
    seen = set()
    for bm in product([0, 1, 2], repeat=9):
        # Shift B cyclically: (0,1,2) -> (1,2,0)
        b1 = (bm[1], bm[2], bm[0], bm[4], bm[5], bm[3], bm[7], bm[8], bm[6])
        b2 = (bm[2], bm[0], bm[1], bm[5], bm[3], bm[4], bm[8], bm[6], bm[7])
        canon = min(bm, b1, b2)
        if canon not in seen:
            seen.add(canon)
            orbits.append(canon)
    print(f"3x3 B-M orbits mod C3: {len(orbits)}")

    for mname, marcs in M_types:
        # Non-edges inside M:
        m_adj_set = set(marcs) | set((v, u) for (u, v) in marcs)
        m_nonedges = [(u, v) for u in M for v in M if u < v and (u, v) not in m_adj_set]
        total = 0
        fails_noU = 0
        fails_withU = 0
        for bm in orbits:
            # Triangle-free check: for each non-edge (mi, mj) in M, no b can be ~ to both mi and mj!
            tri = False
            for (u, v) in m_nonedges:
                iu, iv = u - 4, v - 4
                for bi in range(3):
                    if bm[iu * 3 + bi] == 2 and bm[iv * 3 + bi] == 2:
                        tri = True
                        break
                if tri:
                    break
            if tri:
                continue
            adj_H = [0] * n_H
            adj_H[1] |= (1 << 2); adj_H[2] |= (1 << 3); adj_H[3] |= (1 << 1)
            adj_H[4] |= 1; adj_H[5] |= 1; adj_H[6] |= 1
            for u, v in marcs:
                adj_H[u] |= (1 << v)
            for mi in range(3):
                mv = 4 + mi
                for bi in range(3):
                    bv = 1 + bi
                    r = bm[mi * 3 + bi]
                    if r == 0: adj_H[bv] |= (1 << mv)
                    elif r == 1: adj_H[mv] |= (1 << bv)
            # Base in-degrees of M = {4, 5, 6}
            indeg = [sum(1 for u in range(1, n_H) if (adj_H[u] >> mv) & 1) for mv in M]
            if any(d + 1 < 2 for d in indeg):
                continue
            # Check MINIMAL a_to_M masks that satisfy delta^-(M-) >= 2 and SC!
            # Actually test ALL 8 a_to_M masks that satisfy delta^-(M-) >= 2 (monotone, so checking minimal suffices,
            # let's just check all valid a_bits — it's tiny!)
            # Even faster: find minimal valid a_bits (since adding arcs from a* to M only adds QKs without changing cov1 of any QK!)
            valid_a = []
            for a_bits in range(8):
                if any(indeg[mi] + ((a_bits >> mi) & 1) < 2 for mi in range(3)):
                    continue
                a_to_M = 0
                for mi in range(3):
                    if (a_bits >> mi) & 1:
                        a_to_M |= (1 << (4 + mi))
                # SC check on M
                sc_ok = True
                for smask in range(1, 8):
                    S_bits = smask << 4
                    if a_to_M & S_bits:
                        continue
                    if not any(adj_H[u] & S_bits for u in range(1, n_H) if not ((S_bits >> u) & 1)):
                        sc_ok = False
                        break
                if sc_ok:
                    valid_a.append(a_bits)
            # Keep only inclusion-minimal valid_a!
            min_a = [a for a in valid_a if not any((b != a and (b & a) == b) for b in valid_a)]
            for a_bits in min_a:
                a_to_M = 0
                for mi in range(3):
                    if (a_bits >> mi) & 1:
                        a_to_M |= (1 << (4 + mi))
                total += 1
                covs = get_Htilde_covs(3, 3, adj_H, a_to_M)
                ok, _ = fast_check_half(8, covs)
                if not ok:
                    fails_noU += 1
                    tU = solve_wlqk_with_u_in_U(7, B, M, covs)
                    if tU < Fraction(1, 2):
                        fails_withU += 1
                        if fails_withU <= 3:
                            print(f"  FAIL (3,3) M={mname} even with u* in U: tU={tU}, a_bits={a_bits}, bm={bm}, adj_H={adj_H}")
        print(f"EXHAUSTIVE (3, 3) M={mname} [d->=2, minimal a*->M]: total={total}, fails_noU={fails_noU}, fails_withU={fails_withU}")

exhaustive_5_1()
exhaustive_3_3()
