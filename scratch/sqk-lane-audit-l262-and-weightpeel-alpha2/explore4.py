from fractions import Fraction
import random

def complement_adj(adj):
    n = len(adj)
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    return [(full ^ (1 << u)) & ~(adj[u] | in_adj[u]) for u in range(n)]

def is_sc(adj):
    n = len(adj)
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lb = nxt & -nxt
                v = lb.bit_length() - 1
                vis |= lb
                q.append(v)
                nxt ^= lb
        if vis != (1 << n) - 1:
            return False
    return True

def nplus_closed(adj, mask):
    cov = mask
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        cov |= adj[u]
        m ^= lb
    return cov

def npp_closed(adj, mask):
    return nplus_closed(adj, nplus_closed(adj, mask))

def is_indep(adj, mask):
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lb
    return True

def is_qk(adj, mask):
    return is_indep(adj, mask) and npp_closed(adj, mask) == (1 << len(adj)) - 1

def all_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    res = []
    for mask in range(1, 1 << n):
        if is_indep(adj, mask) and npp_closed(adj, mask) == full:
            res.append(mask)
    return res

def exact_lp_minimax(n, cov_masks):
    m = len(cov_masks)
    tab = []
    for j, mask in enumerate(cov_masks):
        row = [Fraction(1 if (mask >> v) & 1 else 0) for v in range(n)]
        row += [Fraction(1 if i == j else 0) for i in range(m)]
        row.append(Fraction(1))
        tab.append(row)
    obj = [Fraction(-1) for _ in range(n)] + [Fraction(0) for _ in range(m)] + [Fraction(0)]
    tab.append(obj)
    basis = [n + j for j in range(m)]
    num_vars = n + m
    while True:
        enter = -1
        for c in range(num_vars):
            if tab[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            if tab[r][enter] > 0:
                ratio = tab[r][num_vars] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(num_vars + 1)]
        basis[leave] = enter
    val = tab[m][num_vars]
    w = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            w[basis[r]] = tab[r][num_vars] / val
    return Fraction(1) / val, w

def test_digon_supp3():
    print("=== 1. DIGON |supp(w)| = 3 CHECK ===")
    rng = random.Random(42)
    min_cov = Fraction(1)
    for _ in range(200):
        n = 6
        adj = [0] * n
        adj[0] = 6; adj[1] = 5; adj[2] = 3
        for u in range(n):
            for v in range(n):
                if u == v or (u < 3 and v < 3):
                    continue
                if rng.random() < 0.4:
                    adj[u] |= (1 << v)
        qks = all_qks(adj)
        w = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0)]
        best = max(sum(w[v] for v in range(n) if (nplus_closed(adj, q) >> v) & 1) for q in qks)
        if best < min_cov:
            min_cov = best
    print(f"  min QK cov over 200 random digon |supp|=3 graphs: {min_cov}")

def weighted_king_pair(adj, w, x):
    n = len(adj)
    comp = complement_adj(adj)
    nx = comp[x]
    if nx == 0:
        return 1 << x
    best_k = -1
    best_key = None
    m = nx
    while m:
        lb = m & -m
        k = lb.bit_length() - 1
        cov_sub = (1 << k) | (adj[k] & nx)
        w_cov = sum(w[v] for v in range(n) if (cov_sub >> v) & 1)
        d_sub = bin(adj[k] & nx).count("1")
        key = (w_cov, d_sub)
        if best_key is None or key > best_key:
            best_key = key
            best_k = k
        m ^= lb
    return (1 << x) | (1 << best_k)

def repair_qw(adj, w, x):
    n = len(adj)
    full = (1 << n) - 1
    q = weighted_king_pair(adj, w, x)
    if is_qk(adj, q):
        return q, 0
    visited = {x}
    for step in range(1, n + 1):
        zx = full ^ npp_closed(adj, q)
        best_z = -1
        best_key = None
        m = zx
        while m:
            lb = m & -m
            z = lb.bit_length() - 1
            cov_z = (1 << z) | adj[z]
            wz = sum(w[v] for v in range(n) if (cov_z >> v) & 1)
            dz = bin(adj[z] & zx).count("1")
            key = (wz, dz)
            if best_key is None or key > best_key:
                best_key = key
                best_z = z
            m ^= lb
        if is_qk(adj, 1 << best_z):
            return 1 << best_z, step
        q = weighted_king_pair(adj, w, best_z)
        if is_qk(adj, q):
            return q, step
        if best_z in visited:
            return None, -1
        visited.add(best_z)
    return None, -1

def clebsch_oriented(rng):
    comp = [0] * 16
    for u in range(16):
        for v in range(u + 1, 16):
            d = bin(u ^ v).count("1")
            if d == 1 or d == 4:
                comp[u] |= (1 << v)
                comp[v] |= (1 << u)
    for u in range(16):
        m = comp[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            assert (comp[u] & comp[v]) == 0
            m ^= lb
    for _ in range(100):
        adj = [0] * 16
        for u in range(16):
            for v in range(u + 1, 16):
                if (comp[u] >> v) & 1:
                    continue
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if is_sc(adj):
            return adj
    return None

def test_adversarial_repair_qw():
    print("\n=== 2. ADVERSARIAL repair_qw BENCHMARK (LP-OPTIMAL + RANDOM WEIGHTS) ===")
    rng = random.Random(202604)
    adj_d6 = [0] * 6
    for i in range(6):
        adj_d6[i] = (1 << ((i + 1) % 6)) | (1 << ((i + 2) % 6))
    adj_g8_nokr = [16, 68, 136, 34, 14, 87, 157, 59]
    adj_g9_kr = [384, 260, 264, 258, 161, 193, 145, 270, 112]
    named = [("D6*", adj_d6), ("G_8^noKR", adj_g8_nokr), ("G_9^KR", adj_g9_kr)]
    for i in range(5):
        named.append((f"Clebsch_{i}", clebsch_oriented(rng)))

    for name, adj in named:
        n = len(adj)
        ws = [("unif", [Fraction(1, n)] * n)]
        if n <= 10:
            qks = all_qks(adj)
            lp, w_opt = exact_lp_minimax(n, [nplus_closed(adj, q) for q in qks])
            ws.append((f"LP_opt({lp})", w_opt))
        else:
            w_r = [Fraction(rng.randint(1, 5)) for _ in range(n)]
            s = sum(w_r)
            ws.append(("rand", [x / s for x in w_r]))
        for wname, w in ws:
            avg = Fraction(0)
            fails = 0
            non_qk = 0
            for x in range(n):
                q0 = weighted_king_pair(adj, w, x)
                if not is_qk(adj, q0):
                    non_qk += 1
                qr, st = repair_qw(adj, w, x)
                if qr is None:
                    fails += 1
                else:
                    cov = sum(w[v] for v in range(n) if (nplus_closed(adj, qr) >> v) & 1)
                    avg += w[x] * cov
            print(f"  {name:10s} [{wname:12s}]: non_qk={non_qk}, fails={fails}, rep_avg={avg} ({float(avg):.4f})")

test_digon_supp3()
test_adversarial_repair_qw()
