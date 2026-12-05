import random
from fractions import Fraction

def all_qks(n, adj):
    """Return list of all independent QKs as bitmasks. adj[u] is bitmask of N^+(u)."""
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    both = [adj[u] | in_adj[u] | (1 << u) for u in range(n)]
    qks = []
    def dfs(start, cur, avail, cov1):
        cov2 = cov1
        m = cov1
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            cov2 |= adj[u]
            m ^= lsb
        if cov2 == full:
            qks.append(cur)
        m = avail
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            if u < start:
                continue
            dfs(u + 1, cur | (1 << u), avail & ~both[u], cov1 | (1 << u) | adj[u])
    dfs(0, 0, full, 0)
    return qks

def is_sf(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def solve_fsp_exact(n, adj, qks=None):
    if qks is None:
        qks = all_qks(n, adj)
    if not qks:
        return None, None
    m = len(qks)
    cov1 = []
    sizes = []
    for q in qks:
        c = q
        tmp = q
        sz = 0
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            c |= adj[u]
            sz += 1
            tmp ^= lsb
        cov1.append(c)
        sizes.append(sz)

    q0 = None
    for i, sz in enumerate(sizes):
        if 2 * sz <= n:
            q0 = i
            break
    if q0 is None:
        return Fraction(-1), None

    num_vars = m + 1 + n + 1
    nrows = n + 2
    ncols = num_vars
    tab = [[Fraction(0)] * (ncols + 1) for _ in range(nrows + 1)]
    for v in range(n):
        for i in range(m):
            if (cov1[i] >> v) & 1:
                tab[v][i] = Fraction(-1)
        tab[v][m] = Fraction(1)
        tab[v][m + 1 + v] = Fraction(1)
        tab[v][ncols] = Fraction(0)
    for i in range(m):
        tab[n][i] = Fraction(sizes[i])
    tab[n][m + 1 + n] = Fraction(1)
    tab[n][ncols] = Fraction(n, 2)
    for i in range(m):
        tab[n + 1][i] = Fraction(1)
    tab[n + 1][ncols] = Fraction(1)
    tab[nrows][m] = Fraction(-1)

    basis = [m + 1 + v for v in range(n)] + [m + 1 + n, q0]
    for r in range(nrows + 1):
        if r == n + 1:
            continue
        factor = tab[r][q0]
        if factor != 0:
            for c in range(ncols + 1):
                tab[r][c] -= factor * tab[n + 1][c]

    while True:
        enter = -1
        for c in range(ncols):
            if tab[nrows][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        min_ratio = None
        for r in range(nrows):
            if tab[r][enter] > 0:
                ratio = tab[r][ncols] / tab[r][enter]
                if leave == -1 or ratio < min_ratio or (ratio == min_ratio and basis[r] < basis[leave]):
                    min_ratio = ratio
                    leave = r
        if leave == -1:
            break
        piv = tab[leave][enter]
        for c in range(ncols + 1):
            tab[leave][c] /= piv
        for r in range(nrows + 1):
            if r == leave:
                continue
            factor = tab[r][enter]
            if factor != 0:
                for c in range(ncols + 1):
                    tab[r][c] -= factor * tab[leave][c]
        basis[leave] = enter

    t_opt = tab[nrows][ncols]
    sol = {}
    for r in range(nrows):
        b = basis[r]
        if b < m and tab[r][ncols] > 0:
            sol[qks[b]] = tab[r][ncols]
    return t_opt, sol

def random_okp(k, rng, p_arc=0.45):
    mode = rng.choice(['acyc', 'bip', 'sym'])
    adj = [0] * k
    if mode == 'acyc':
        perm = list(range(k))
        rng.shuffle(perm)
        for i in range(k):
            for j in range(i + 1, k):
                if rng.random() < p_arc:
                    adj[perm[i]] |= (1 << perm[j])
    elif mode == 'bip':
        side = [rng.randint(0, 1) for _ in range(k)]
        for i in range(k):
            for j in range(k):
                if side[i] != side[j] and rng.random() < p_arc:
                    adj[i] |= (1 << j)
    else:
        for i in range(k):
            for j in range(i + 1, k):
                if rng.random() < p_arc:
                    adj[i] |= (1 << j)
                    adj[j] |= (1 << i)
    return adj

def make_v_plus_twokp(n, rng, require_H_sf=True):
    k = n - 1
    k1 = rng.randint(1, k - 1)
    k2 = k - k1
    for _ in range(200):
        a1 = random_okp(k1, rng, rng.uniform(0.25, 0.7))
        a2 = random_okp(k2, rng, rng.uniform(0.25, 0.7))
        adj = [0] * n
        for i in range(k1):
            for j in range(k1):
                if (a1[i] >> j) & 1:
                    adj[1 + i] |= (1 << (1 + j))
        for i in range(k2):
            for j in range(k2):
                if (a2[i] >> j) & 1:
                    adj[1 + k1 + i] |= (1 << (1 + k1 + j))
        p_cross = rng.uniform(0.2, 0.7)
        for i in range(k1):
            for j in range(k2):
                if rng.random() < p_cross:
                    adj[1 + i] |= (1 << (1 + k1 + j))
                if rng.random() < p_cross:
                    adj[1 + k1 + j] |= (1 << (1 + i))
        if require_H_sf:
            h_in = [0] * k
            for u in range(1, n):
                for v in range(1, n):
                    if (adj[u] >> v) & 1:
                        h_in[v - 1] += 1
            if any(d == 0 for d in h_in):
                continue
        p_v = rng.uniform(0.2, 0.7)
        for u in range(1, n):
            if rng.random() < p_v:
                adj[0] |= (1 << u)
            if rng.random() < p_v:
                adj[u] |= (1 << 0)
        if is_sf(n, adj):
            return adj
    return None

def test_target2():
    rng = random.Random(2026)
    print("=== Target 2 Probe: D_0 = {v} u H* (SF Two-KP) ===")
    min_t = Fraction(1)
    cnt = 0
    for n in [7, 8, 9]:
        for _ in range(40):
            adj = make_v_plus_twokp(n, rng, require_H_sf=True)
            if adj is None:
                continue
            t, sol = solve_fsp_exact(n, adj)
            cnt += 1
            if t < min_t:
                min_t = t
            if t < Fraction(1, 2):
                print("COUNTEREXAMPLE!", n, adj, t)
    print(f"Tested {cnt} SF D_0 instances (n=7..9): min t_opt = {min_t} ({float(min_t):.4f})")

    print("=== Target 2 Probe: D = {v} u H (non-SF H, c-back) ===")
    min_t_cb = Fraction(1)
    cnt_cb = 0
    for n in [7, 8, 9]:
        for _ in range(40):
            adj = make_v_plus_twokp(n, rng, require_H_sf=False)
            if adj is None:
                continue
            t, sol = solve_fsp_exact(n, adj)
            cnt_cb += 1
            if t < min_t_cb:
                min_t_cb = t
            if t < Fraction(1, 2):
                print("COUNTEREXAMPLE c-back!", n, adj, t)
    print(f"Tested {cnt_cb} non-SF-H instances (n=7..9): min t_opt = {min_t_cb} ({float(min_t_cb):.4f})")

def test_target3_lifts():
    print("\n=== Target 3 Probe: FSP Lifts under d^+(v)=1 and d^-(v)=1 ===")
    p7 = [0] * 7
    for i in range(7):
        for d in (1, 2, 4):
            p7[i] |= (1 << ((i + d) % 7))
    t_p7, _ = solve_fsp_exact(7, p7)
    print(f"P_7 exact t_opt = {t_p7}")

    rng = random.Random(31415)
    for label, mode in [('digon d^+=1', 'dig_dp1'), ('oriented d^+=1', 'ori_dp1'),
                        ('oriented d^-=1', 'ori_dm1'), ('digon d^-=1', 'dig_dm1')]:
        min_t = Fraction(1)
        fails = 0
        for _ in range(60):
            adj = list(p7) + [0]
            u = rng.randrange(7)
            if mode == 'dig_dp1':
                adj[7] = (1 << u)
                adj[u] |= (1 << 7)
                for w in range(7):
                    if w != u and rng.random() < 0.4:
                        adj[w] |= (1 << 7)
            elif mode == 'ori_dp1':
                adj[7] = (1 << u)
                in_cnt = 0
                for w in range(7):
                    if w != u and rng.random() < 0.4:
                        adj[w] |= (1 << 7)
                        in_cnt += 1
                if in_cnt == 0:
                    adj[(u + 1) % 7] |= (1 << 7)
            elif mode == 'ori_dm1':
                adj[u] |= (1 << 7)
                for w in range(7):
                    if w != u and rng.random() < 0.4:
                        adj[7] |= (1 << w)
            elif mode == 'dig_dm1':
                adj[u] |= (1 << 7)
                adj[7] = (1 << u)
                for w in range(7):
                    if w != u and rng.random() < 0.4:
                        adj[7] |= (1 << w)
            t, _ = solve_fsp_exact(8, adj)
            if t < min_t:
                min_t = t
            if t < Fraction(1, 2):
                fails += 1
        print(f"  {label} on P_7 (60 trials): fails={fails}, min t_opt={min_t} ({float(min_t):.4f})")

if __name__ == '__main__':
    test_target2()
    test_target3_lifts()
