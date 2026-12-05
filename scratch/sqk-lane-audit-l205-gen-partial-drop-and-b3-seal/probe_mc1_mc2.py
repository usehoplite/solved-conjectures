import random
from fractions import Fraction
from probe_t3 import gen_k2k1_remaining, all_pairs_dist2, kings, is_alpha2, is_sf

def all_qks(n, adj):
    full = (1 << n) - 1
    d2 = all_pairs_dist2(n, adj)
    qks = []
    for u in range(n):
        if d2[u] == full:
            qks.append(1 << u)
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if (d2[u] | d2[v]) == full:
                qks.append((1 << u) | (1 << v))
    return qks

def exact_lp_max_min_cov(n, adj, qks, target_verts):
    m = len(target_verts)
    k = len(qks)
    if k == 0:
        return Fraction(0)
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
    nr = m + 1
    nc = nv + nr + 1
    tab = [[Fraction(0)] * nc for _ in range(nr + 1)]
    for i, v in enumerate(target_verts):
        for j in range(k):
            if (cov[j] >> v) & 1:
                tab[i][j] = Fraction(-1)
        tab[i][k] = Fraction(1)
        tab[i][nv + i] = Fraction(1)
        tab[i][nc - 1] = Fraction(0)
    for j in range(k):
        tab[m][j] = Fraction(1)
    tab[m][nv + m] = Fraction(1)
    tab[m][nc - 1] = Fraction(1)
    tab[nr][k] = Fraction(-1)

    basis = [nv + i for i in range(nr)]
    for _ in range(5000):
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

if __name__ == "__main__":
    print("=== MICRO-CASE 1: v*-avoiding StrongSim on V\\{v*} ===")
    checked = 0
    fails = 0
    min_t = Fraction(1)
    exc_count = 0
    for n in [6, 7, 8, 9]:
        for (_, adj, K, U0, U1, U2) in gen_k2k1_remaining(n, 80, seed=300 + n):
            U01 = U0 & U1
            if bin(U01).count("1") != 1:
                continue
            vstar = (U01 & -U01).bit_length() - 1
            has_qy = False
            for y in K:
                if y == vstar or not ((adj[y] >> vstar) & 1):
                    continue
                for b in [None, 0, 1, 2]:
                    if b is not None and (((adj[y] >> b) & 1) or ((adj[b] >> y) & 1)):
                        continue
                    cov = (1 << y) | adj[y]
                    if b is not None:
                        cov |= (1 << b) | adj[b]
                    if (cov & 7) == 7:
                        has_qy = True
                        break
                if has_qy:
                    break
            if not has_qy:
                exc_count += 1
            qks = [q for q in all_qks(n, adj) if not ((q >> vstar) & 1)]
            target = [v for v in range(n) if v != vstar]
            t = exact_lp_max_min_cov(n, adj, qks, target)
            checked += 1
            if t < min_t:
                min_t = t
            if t < Fraction(1, 2):
                fails += 1
                print(f"  FAIL! n={n} v*={vstar} t={t} has_qy={has_qy} U0={bin(U0)} U1={bin(U1)} U2={bin(U2)}")
    print(f"Checked {checked} singleton-U01 instances (incl. {exc_count} without Q*(y)): fails={fails}, min_t={min_t}")

    print("\n=== MICRO-CASE 2: Targeted search for x in A1\\N^-(0) with BOTH N0+(x), N0-(x) != empty ===")
    rng = random.Random(777)
    found_mc2 = 0
    for trial in range(50000):
        n = 8
        adj = [0] * n
        adj[1] |= (1 << 2)
        adj[3] |= (1 << 0) | (1 << 1) | (1 << 2)
        adj[4] |= (1 << 3) | (1 << 1)
        adj[0] |= (1 << 5)
        adj[3] |= (1 << 5)
        adj[6] |= (1 << 0)
        if rng.random() < 0.5:
            adj[5] |= (1 << 6)
        else:
            adj[6] |= (1 << 5)
        fixed = {(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(3,4),(0,5),(3,5),(4,5),(0,6),(4,6),(5,6)}
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) in fixed:
                    continue
                r = rng.random()
                if r < 0.45:
                    adj[u] |= (1 << v)
                elif r < 0.90:
                    adj[v] |= (1 << u)
                elif r < 0.95:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
        if not is_sf(n, adj) or not is_alpha2(n, adj):
            continue
        K, d2 = kings(n, adj)
        B = [u for u in range(n) if u not in K]
        if B != [0, 1, 2]:
            continue
        full = (1 << n) - 1
        U0, U1, U2 = full ^ d2[0], full ^ d2[1], full ^ d2[2]
        if not (((U0 & U1) >> 3) & 1) or (U0 & U2) == 0:
            continue
        found_mc2 += 1
        if found_mc2 <= 3:
            print(f"  FOUND real K2+K1 with BOTH N0+(4)={5}, N0-(4)={6}! adj={adj}, U0={U0}, U1={U1}, U2={U2}")
    print(f"Total found_mc2 in 50k targeted trials: {found_mc2}")
