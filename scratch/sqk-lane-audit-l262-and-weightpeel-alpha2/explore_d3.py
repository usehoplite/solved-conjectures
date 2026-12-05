from fractions import Fraction
import random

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

def indep_sets(adj):
    n = len(adj)
    res = []
    for mask in range(1, 1 << n):
        ok = True
        m = mask
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if adj[u] & mask:
                ok = False
                break
            m ^= lb
        if ok:
            res.append(mask)
    return res

def is_qk(adj, mask):
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lb
    return npp_closed(adj, mask) == (1 << len(adj)) - 1

def all_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    return [m for m in indep_sets(adj) if npp_closed(adj, m) == full]

def gen_d3(n, rng):
    for _ in range(5000):
        comp = [0] * n
        deg = [0] * n
        edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
        rng.shuffle(edges)
        p = rng.uniform(0.2, 0.7)
        for u, v in edges:
            if rng.random() > p:
                continue
            if deg[u] >= 3 or deg[v] >= 3:
                continue
            if comp[u] & comp[v]:
                continue
            comp[u] |= (1 << v)
            comp[v] |= (1 << u)
            deg[u] += 1
            deg[v] += 1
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

def test_d3_is_max_cases():
    rng = random.Random(12345)
    total_cases = 0
    non_qk_s = 0
    all3_qk_avg_lt_half = 0
    some_pair_non_qk = 0
    replacement_fails = 0
    min_best_qk = Fraction(1)

    # Also include G_8^{noKR}
    adj_g8 = [16, 68, 136, 34, 14, 87, 157, 59]
    graphs = [adj_g8]
    for n in [7, 8, 9, 10, 11]:
        for _ in range(40):
            g = gen_d3(n, rng)
            if g:
                graphs.append(g)

    for adj in graphs:
        n = len(adj)
        full = (1 << n) - 1
        comp = complement_adj(adj)
        iss = indep_sets(adj)
        qks = all_qks(adj)
        # Test 5 random weights including sparse weights
        for trial in range(5):
            if trial == 0:
                w_raw = [Fraction(1, n)] * n
            elif trial == 1:
                w_raw = [Fraction(rng.choice([0, 0, 0, 1, 1, 2])) for _ in range(n)]
            else:
                w_raw = [Fraction(rng.randint(0, 10)) for _ in range(n)]
            if sum(w_raw) == 0:
                continue
            s_sum = sum(w_raw)
            w = [x / s_sum for x in w_raw]
            total_cases += 1
            # Find IS maximizing (w(N+[S]), |N+[S]|)
            best_s = max(iss, key=lambda s: (
                sum(w[v] for v in range(n) if (nplus_closed(adj, s) >> v) & 1),
                bin(nplus_closed(adj, s)).count("1")
            ))
            if is_qk(adj, best_s):
                continue
            non_qk_s += 1
            u_mask = full ^ npp_closed(adj, best_s)
            # Find king u* of U
            u_star = -1
            m = u_mask
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                c1 = (1 << u) | (adj[u] & u_mask)
                c2 = c1
                t = c1
                while t:
                    lb2 = t & -t
                    v = lb2.bit_length() - 1
                    c2 |= (adj[v] & u_mask)
                    t ^= lb2
                if c2 == u_mask:
                    u_star = u
                    break
                m ^= lb
            assert u_star != -1
            b_mask = comp[u_star]
            assert bin(b_mask).count("1") == 3
            b_list = [v for v in range(n) if (b_mask >> v) & 1]
            pairs = [(1 << u_star) | (1 << b) for b in b_list]
            qk_flags = [is_qk(adj, p) for p in pairs]
            if all(qk_flags):
                avg = sum(sum(w[v] for v in range(n) if (nplus_closed(adj, p) >> v) & 1) for p in pairs) / 3
                if avg < Fraction(1, 2):
                    all3_qk_avg_lt_half += 1
            else:
                some_pair_non_qk += 1
            # Check max QK coverage
            best_qk_cov = max(sum(w[v] for v in range(n) if (nplus_closed(adj, q) >> v) & 1) for q in qks)
            if best_qk_cov < min_best_qk:
                min_best_qk = best_qk_cov
            # Test: for each non-QK pair P_i = {u*, b_i}, check if EVERY z in Z_i has a king-pair Q_w(z) (or {z}) that is a QK!
            # Even simpler: check if max over {all QKs of size <= 2 that intersect {u*} u B u Z} >= 1/2
            cand_qks = []
            for i, p in enumerate(pairs):
                if qk_flags[i]:
                    cand_qks.append(p)
                else:
                    zi = full ^ npp_closed(adj, p)
                    # pick max-weight-out-cov z in zi
                    z_list = [v for v in range(n) if (zi >> v) & 1]
                    found = False
                    for z in z_list:
                        if is_qk(adj, 1 << z):
                            cand_qks.append(1 << z)
                            found = True
                            break
                        # or {z, k} for k in comp[z]
                        for k in range(n):
                            if ((comp[z] >> k) & 1) and is_qk(adj, (1 << z) | (1 << k)):
                                cand_qks.append((1 << z) | (1 << k))
                                found = True
                                break
                        if found:
                            break
                    if not found:
                        replacement_fails += 1

    print(f"total_cases={total_cases}, non_qk_s={non_qk_s}")
    print(f"  all3_qk_avg_lt_half={all3_qk_avg_lt_half}")
    print(f"  some_pair_non_qk={some_pair_non_qk}")
    print(f"  replacement_fails={replacement_fails}")
    print(f"  min_best_qk={min_best_qk}")

test_d3_is_max_cases()
