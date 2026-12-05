import random
from fractions import Fraction
from test_c4_closure import generate_c4_proxy_graphs, nplus_closed

def all_qks(n, out, inn):
    full = (1 << n) - 1
    res = []
    def dfs(i, cur, forb):
        if i == n:
            if nplus_closed(out, nplus_closed(out, cur)) == full:
                res.append(cur)
            return
        dfs(i + 1, cur, forb)
        if not (forb & (1 << i)):
            dfs(i + 1, cur | (1 << i), forb | out[i] | inn[i])
    dfs(0, 0, 0)
    return res

def phi(out, p, m, Q):
    n = len(out)
    n1 = nplus_closed(out, Q)
    p_cov = sum(p[v] for v in range(n) if n1 & (1 << v))
    m_hit = sum(m[v] for v in range(n) if Q & (1 << v))
    return p_cov - Fraction(sum(p), 2) + Fraction(sum(m), 2) - m_hit

def phi_dist(out, p, m, dist):
    # dist: list of (Fraction prob, Q mask)
    assert sum(pr for pr, _ in dist) == 1
    assert all(pr >= 0 for pr, _ in dist)
    return sum(pr * phi(out, p, m, Q) for pr, Q in dist)

def build_mu_k0(out, inn, x, B_P):
    # x in K^(0): no arcs from B, covers >=2 of B. Find Q_x ni x with m(Q_x)=0 covering B_P.
    miss = [b for b in B_P if not (out[x] & (1 << b))]
    if not miss:
        return [(Fraction(1), 1 << x)]
    if len(miss) == 1:
        return [(Fraction(1), (1 << x) | (1 << miss[0]))]
    # len(miss) == 2: must be adjacent pair on C4 (1->0->3->2->1)
    a, b = miss
    if out[a] & (1 << b):
        return [(Fraction(1), (1 << x) | (1 << a))]
    else:
        assert out[b] & (1 << a)
        return [(Fraction(1), (1 << x) | (1 << b))]

def build_mu_k1(out, inn, y):
    # y in K^(1): unique in-neighbor b0 in B (b0->y), y->b3, y non-adj b1.
    # Find b0:
    in_b = [b for b in range(4) if inn[y] & (1 << b)]
    assert len(in_b) == 1
    b0 = in_b[0]
    b1 = (b0 + 1) % 4
    b2 = (b0 + 2) % 4
    # y is non-adj to b1. If y->b2, {y, b1} covers all 4 of B, so 1/2{y,b1} + 1/2{y} covers all B w/ prob >= 1/2.
    # Else y is non-adj to b2 too, so 1/2{y,b1} + 1/2{y,b2} covers all B w/ prob >= 1/2.
    if out[y] & (1 << b2):
        return [(Fraction(1, 2), (1 << y) | (1 << b1)), (Fraction(1, 2), 1 << y)]
    else:
        return [(Fraction(1, 2), (1 << y) | (1 << b1)), (Fraction(1, 2), (1 << y) | (1 << b2))]

def solve_c4_constructive(n, out, inn, p, m):
    full = (1 << n) - 1
    K = list(range(4, n))
    P = [v for v in range(n) if p[v] > 0]
    B_P = [v for v in range(4) if p[v] > 0]
    K_P = [v for v in K if p[v] > 0]
    if not P:
        if len(K) >= 2:
            return [(Fraction(1, 2), 1 << K[0]), (Fraction(1, 2), 1 << K[1])], "P_empty_2K"
        else:
            return [(Fraction(1, 2), (1<<0)|(1<<2)), (Fraction(1, 2), (1<<1)|(1<<3))], "P_empty_C4"

    K0 = [k for k in K if (inn[k] & 15) == 0]
    K2 = [k for k in K if (inn[k] & 0b0101) and (inn[k] & 0b1010)]
    K1 = [k for k in K if k not in K0 and k not in K2]

    q02_ok = (nplus_closed(out, nplus_closed(out, (1<<0)|(1<<2))) == full)
    q13_ok = (nplus_closed(out, nplus_closed(out, (1<<1)|(1<<3))) == full)

    candidates = []
    if q02_ok and q13_ok:
        candidates.append(([(Fraction(1, 2), (1<<0)|(1<<2)), (Fraction(1, 2), (1<<1)|(1<<3))], "nu_B"))

    # Build alpha<=2 1-cover distribution on K_P, upgrading singletons in K0/K1!
    if K_P:
        w_tot = sum(p[x] for x in K_P)
        dist = []
        for x in K_P:
            pr_x = Fraction(p[x], w_tot)
            non_adj = [y for y in K_P if y != x and not (out[x] & (1 << y)) and not (out[y] & (1 << x))]
            if not non_adj:
                if x in K0:
                    for pr2, Q in build_mu_k0(out, inn, x, B_P):
                        dist.append((pr_x * pr2, Q))
                elif x in K1:
                    for pr2, Q in build_mu_k1(out, inn, x):
                        dist.append((pr_x * pr2, Q))
                else:
                    dist.append((pr_x, 1 << x))
            else:
                # Pick best y in non_adj maximizing p(N+[y] cap non_adj)
                best_y = max(non_adj, key=lambda y: sum(p[z] for z in non_adj if z == y or (out[y] & (1 << z))))
                dist.append((pr_x, (1 << x) | (1 << best_y)))
        candidates.append((dist, "nu_KP_upgraded"))

    # Also try: if K0 != empty, pick a king k0 in K0 not 2-reached by I0 or I1!
    for k0 in K0:
        # {k0, b} covering B_P, or 1/2{k0, b} + 1/2...
        mu0 = build_mu_k0(out, inn, k0, B_P)
        candidates.append((mu0, f"single_K0_{k0}"))
        # Also 50/50 with another vertex if k0 in M
        for x in K:
            if x != k0:
                candidates.append(([(Fraction(1, 2) * pr, Q) for pr, Q in mu0] + [(Fraction(1, 2), 1 << x)], f"half_K0_{k0}_{x}"))

    # Also try all singletons and upgraded singletons in K_P
    for x in K_P:
        if x in K0:
            candidates.append((build_mu_k0(out, inn, x, B_P), f"mu_k0_{x}"))
        elif x in K1:
            candidates.append((build_mu_k1(out, inn, x), f"mu_k1_{x}"))
        else:
            candidates.append(([(Fraction(1), 1 << x)], f"sing_{x}"))

    for dist, name in candidates:
        if phi_dist(out, p, m, dist) >= 0:
            return dist, name
    return None, "FAIL"

graphs = generate_c4_proxy_graphs(60)
rng = random.Random(12345)
passes = 0
fails = 0
fail_cases = []
for gidx, (n, out, inn, q02, q13) in enumerate(graphs):
    for wtype in range(5):
        p = [0] * n
        m = [0] * n
        if wtype == 0:
            # Zero m-surplus, uniform on all vertices
            p = [1] * n
        elif wtype == 1:
            # Zero m-surplus, adversarial random weights on B and K
            for v in range(n): p[v] = rng.randint(0, 20)
            if sum(p) == 0: p[0] = 1
        elif wtype == 2:
            # Heavy m on K0!
            for v in range(4): p[v] = rng.randint(1, 10)
            for v in range(4, n):
                if (inn[v] & 15) == 0: m[v] = rng.randint(10, 50)
                else: p[v] = rng.randint(1, 20)
        elif wtype == 3:
            # Heavy K2 and B_P, zero m
            for v in range(4): p[v] = rng.randint(5, 15)
            for v in range(4, n):
                if (inn[v] & 0b0101) and (inn[v] & 0b1010): p[v] = rng.randint(20, 50)
                else: p[v] = rng.randint(0, 5)
        else:
            # Random disjoint P, M
            for v in range(n):
                r = rng.randint(0, 2)
                if r == 1: p[v] = rng.randint(1, 20)
                elif r == 2: m[v] = rng.randint(1, 20)
            if sum(p) + sum(m) == 0: p[0] = 1
        dist, name = solve_c4_constructive(n, out, inn, p, m)
        if dist is not None:
            passes += 1
        else:
            fails += 1
            if len(fail_cases) < 5:
                fail_cases.append((gidx, n, q02, q13, p, m, out, inn))

print(f"C4 constructive test: {passes}/{passes+fails} passed, {fails} failed")
for gidx, n, q02, q13, p, m, out, inn in fail_cases:
    K0 = [k for k in range(4, n) if (inn[k] & 15) == 0]
    K2 = [k for k in range(4, n) if (inn[k] & 0b0101) and (inn[k] & 0b1010)]
    K1 = [k for k in range(4, n) if k not in K0 and k not in K2]
    print(f"  FAIL g={gidx} n={n} q02={q02} q13={q13} K0={K0} K1={K1} K2={K2} p={p} m={m}")
