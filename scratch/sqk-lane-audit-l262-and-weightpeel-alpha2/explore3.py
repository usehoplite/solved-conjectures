from fractions import Fraction
import random

def is_oriented(adj):
    n = len(adj)
    for u in range(n):
        if (adj[u] >> u) & 1:
            return False
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                return False
    return True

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

def complement_adj(adj):
    n = len(adj)
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    return [(full ^ (1 << u)) & ~(adj[u] | in_adj[u]) for u in range(n)]

def is_alpha_le_2(adj):
    comp = complement_adj(adj)
    n = len(adj)
    for u in range(n):
        m = comp[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            if comp[u] & comp[v]:
                return False
            m ^= lb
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

def is_tournament_sub(adj, mask):
    # Check if every pair in mask has an arc between them
    comp = complement_adj(adj)
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if comp[u] & mask:
            return False
        m ^= lb
    return True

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
    """
    Given x, compute Q_w(x). If Q_w(x) is a QK, return it.
    Otherwise, let Z_x = V \ N++[Q_w(x)].
    Try repairing via:
    Strategy 1: pick a max-w(N+[z]) vertex z* in Z_x (which is a king of Z_x if Z_x is tournament),
                then form Q_w(z*) (recursive!) or {z*} if QK!
    Wait: can z* -> x -> ... recurse? Let's trace!
    """
    n = len(adj)
    full = (1 << n) - 1
    q = weighted_king_pair(adj, w, x)
    if is_qk(adj, q):
        return q, 0
    # Iterate: replace x by z* in Z_x maximizing (w(N+[z]), d+(z))
    cur = x
    visited = {x}
    for step in range(1, n + 1):
        zx = full ^ npp_closed(adj, q)
        # pick z in zx maximizing (w(N+_D[z]), d+_Z(z))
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

def gen_random_oriented_sc_alpha2(n, max_delta=None, rng=None):
    if rng is None:
        rng = random.Random(42)
    for _ in range(5000):
        # Build a random triangle-free graph for D_bar
        comp = [0] * n
        deg = [0] * n
        edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
        rng.shuffle(edges)
        p = rng.uniform(0.15, 0.5)
        for u, v in edges:
            if rng.random() > p:
                continue
            if max_delta is not None and (deg[u] >= max_delta or deg[v] >= max_delta):
                continue
            if comp[u] & comp[v]:
                continue
            comp[u] |= (1 << v)
            comp[v] |= (1 << u)
            deg[u] += 1
            deg[v] += 1
        # Orient all remaining pairs randomly
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if (comp[u] >> v) & 1:
                    continue
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if is_sc(adj):
            return adj
    return None

def petersen_oriented(rng):
    # Complement is Petersen graph (10v, 3-regular, triangle-free!)
    edges = [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,7),(7,9),(9,6),(6,8),(8,5),
        (0,5),(1,6),(2,7),(3,8),(4,9)
    ]
    comp = [0] * 10
    for u, v in edges:
        comp[u] |= (1 << v)
        comp[v] |= (1 << u)
    for _ in range(1000):
        adj = [0] * 10
        for u in range(10):
            for v in range(u + 1, 10):
                if (comp[u] >> v) & 1:
                    continue
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if is_sc(adj):
            return adj
    return None

def grotzsch_oriented(rng):
    # Complement is Grotzsch graph (11v, triangle-free!)
    edges = [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,1),(5,4),(6,0),(6,2),(7,1),(7,3),(8,2),(8,4),(9,3),(9,0),
        (10,5),(10,6),(10,7),(10,8),(10,9)
    ]
    comp = [0] * 11
    for u, v in edges:
        comp[u] |= (1 << v)
        comp[v] |= (1 << u)
    for _ in range(1000):
        adj = [0] * 11
        for u in range(11):
            for v in range(u + 1, 11):
                if (comp[u] >> v) & 1:
                    continue
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if is_sc(adj):
            return adj
    return None

def test_repair():
    rng = random.Random(2026)
    graphs = []
    # Named witnesses
    # D6*: 6v oriented SC, complement is 2K_3? No, C_6 or 3K_2
    adj_g8_nokr = [16, 68, 136, 34, 14, 87, 157, 59]
    adj_g9_kr = [384, 260, 264, 258, 161, 193, 145, 270, 112]
    graphs.append(("G_8^noKR", adj_g8_nokr))
    graphs.append(("G_9^KR", adj_g9_kr))
    for i in range(10):
        graphs.append((f"Petersen_{i}", petersen_oriented(rng)))
    for i in range(10):
        graphs.append((f"Grotzsch_{i}", grotzsch_oriented(rng)))
    for n in [7, 8, 9, 10, 11, 12]:
        for i in range(25):
            g = gen_random_oriented_sc_alpha2(n, max_delta=3, rng=rng)
            if g:
                graphs.append((f"rand_D3_n{n}_{i}", g))
        for i in range(25):
            g = gen_random_oriented_sc_alpha2(n, max_delta=None, rng=rng)
            if g:
                graphs.append((f"rand_any_n{n}_{i}", g))

    zx_non_tourn = 0
    non_qk_count = 0
    repair_fail = 0
    avg_drop_below_half = 0
    avg_drop_below_psi = 0
    min_avg = Fraction(1)
    min_max_cov = Fraction(1)

    for name, adj in graphs:
        n = len(adj)
        # Test 3 weight vectors: uniform, random rational, and sparse-ish
        ws = [
            [Fraction(1, n)] * n,
            [Fraction(rng.randint(1, 10)) for _ in range(n)],
            [Fraction(rng.choice([0, 0, 1, 2, 5])) for _ in range(n)],
        ]
        for w_raw in ws:
            s = sum(w_raw)
            if s == 0:
                continue
            w = [x / s for x in w_raw]
            psi_rhs = (1 + sum(x * x for x in w)) / 2
            avg_rep = Fraction(0)
            max_cov = Fraction(0)
            ok_all = True
            for x in range(n):
                q0 = weighted_king_pair(adj, w, x)
                if not is_qk(adj, q0):
                    non_qk_count += 1
                    zx = ((1 << n) - 1) ^ npp_closed(adj, q0)
                    if not is_tournament_sub(adj, zx):
                        zx_non_tourn += 1
                q_rep, steps = repair_qw(adj, w, x)
                if q_rep is None:
                    repair_fail += 1
                    ok_all = False
                    break
                cov = sum(w[v] for v in range(n) if (nplus_closed(adj, q_rep) >> v) & 1)
                avg_rep += w[x] * cov
                if cov > max_cov:
                    max_cov = cov
            if ok_all:
                if avg_rep < min_avg:
                    min_avg = avg_rep
                if max_cov < min_max_cov:
                    min_max_cov = max_cov
                if avg_rep < Fraction(1, 2):
                    avg_drop_below_half += 1
                if avg_rep < psi_rhs:
                    avg_drop_below_psi += 1

    print(f"Tested {len(graphs)} graphs x 3 weights:")
    print(f"  non-QK Q_w(x) encountered: {non_qk_count}")
    print(f"  Z_x NOT a tournament: {zx_non_tourn}")
    print(f"  repair_qw failed (cycle): {repair_fail}")
    print(f"  repaired avg < 1/2: {avg_drop_below_half}")
    print(f"  repaired avg < (1+sum w^2)/2: {avg_drop_below_psi}")
    print(f"  min repaired avg: {float(min_avg):.5f} ({min_avg})")
    print(f"  min max_x cov(Q_rep(x)): {float(min_max_cov):.5f} ({min_max_cov})")

test_repair()
