from fractions import Fraction

def get_qks(n, adj):
    qks = []
    full = (1 << n) - 1
    out = [0] * n
    for u in range(n):
        for v in adj[u]:
            out[u] |= (1 << v)
    for mask in range(1, 1 << n):
        ind = True
        m = mask
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            if out[u] & mask:
                ind = False
                break
        if not ind:
            continue
        r1 = mask
        m = mask
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            r1 |= out[u]
        r2 = r1
        m = r1
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            r2 |= out[u]
        if r2 == full:
            qks.append(mask)
    return qks

def check_jss_dist(n, adj, dist):
    assert sum(dist.values()) == 1, f"sum={sum(dist.values())}"
    qks = set(get_qks(n, adj))
    out = [0] * n
    for u in range(n):
        for v in adj[u]:
            out[u] |= (1 << v)
    p = [Fraction(0)] * n
    c = [Fraction(0)] * n
    for mask, w in dist.items():
        assert w >= 0
        if w == 0:
            continue
        assert mask in qks, f"mask {bin(mask)} not a QK!"
        r1 = mask
        m = mask
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            p[u] += w
            r1 |= out[u]
        for u in range(n):
            if (r1 >> u) & 1:
                c[u] += w
    ok = all(p[u] <= Fraction(1, 2) and c[u] >= Fraction(1, 2) for u in range(n))
    return ok, p, c

# 1. Naive L=2 contraction counterexample (with digon 1->0)
adj_Dp = {0: [1], 1: [0, 3], 2: [3], 3: [1, 2]}
mu_Dp = {(1<<1)|(1<<2): Fraction(1, 2), (1<<3): Fraction(1, 2)}
ok, p, c = check_jss_dist(4, adj_Dp, mu_Dp)
print("L=2 naive counterexample D' JSS valid:", ok, "p=", p, "c=", c)

adj_D2 = {0: [4], 1: [0, 3], 2: [3], 3: [1, 2], 4: [5], 5: [1]}
qks_D2 = get_qks(6, adj_D2)
for name, qm in [("Q1={1,2}", (1<<1)|(1<<2)), ("Q2={3}", (1<<3))]:
    lifts = [q for q in qks_D2 if (q & 0b1111) == qm]
    print(f"  L=2 lifts of {name}: {[ [v for v in range(6) if (q>>v)&1] for q in lifts ]}")

# Naive L=1 contraction counterexample
adj_D1 = {0: [4], 1: [0, 3], 2: [3], 3: [1, 2], 4: [1]}
qks_D1 = get_qks(5, adj_D1)
for name, qm in [("Q1={1,2}", (1<<1)|(1<<2)), ("Q2={3}", (1<<3))]:
    lifts = [q for q in qks_D1 if (q & 0b1111) == qm]
    print(f"  L=1 lifts of {name}: {[ [v for v in range(5) if (q>>v)&1] for q in lifts ]}")

# Purely oriented SC L=2 contraction counterexample
adj_Dp_ori = {0: [1], 1: [3], 2: [0, 4], 3: [2], 4: [1]}
mu_Dp_ori = {(1<<1)|(1<<2): Fraction(1, 2), (1<<3)|(1<<4): Fraction(1, 2)}
ok_ori, p_ori, c_ori = check_jss_dist(5, adj_Dp_ori, mu_Dp_ori)
print("\nOriented L=2 counterexample D' JSS valid:", ok_ori, "p=", p_ori, "c=", c_ori)
adj_D2_ori = {0: [5], 1: [3], 2: [0, 4], 3: [2], 4: [1], 5: [6], 6: [1]}
qks_D2_ori = get_qks(7, adj_D2_ori)
for name, qm in [("Q1={1,2}", (1<<1)|(1<<2)), ("Q2={3,4}", (1<<3)|(1<<4))]:
    lifts = [q for q in qks_D2_ori if (q & 0b11111) == qm]
    print(f"  Oriented L=2 lifts of {name}: {[ [v for v in range(7) if (q>>v)&1] for q in lifts ]}")

# 2. Check L=5 direct contraction formula on dense grid of JSS polytope
def test_L5_formula(a, b1, b2, c1, c2):
    g1 = min(Fraction(1), Fraction(1, 2) / c1) if c1 > 0 else Fraction(0)
    t = min(Fraction(1, 2), b1 + c1)
    beta = (t - g1 * c1) / b1 if b1 > 0 else Fraction(0)
    p3_base = a + (1 - g1) * c1
    r = Fraction(1) - t - p3_base
    delta = (Fraction(1, 2) - p3_base) / r if r > 0 else Fraction(0)
    assert 0 <= g1 <= 1 and 0 <= beta <= 1 and 0 <= delta <= 1
    p1 = 1 - a - t
    c1_u = 1 - t
    p2 = t
    c2_u = 1 - a
    p3 = p3_base + delta * r
    c3_u = p3 + p2
    p4 = t + (1 - delta) * r
    c4_u = p4 + p3
    p5 = p3_base
    c5_u = p5 + p4
    for idx, (pv, cv) in enumerate([(p1,c1_u),(p2,c2_u),(p3,c3_u),(p4,c4_u),(p5,c5_u)], 1):
        assert pv <= Fraction(1, 2) and cv >= Fraction(1, 2), f"Fail u{idx}: p={pv}, c={cv}"
    return True

cnt = 0
for ia in range(4):
    for ib1 in range(4):
        for ib2 in range(4 - ib1):
            for ic1 in range(7 - ia - ib1 - ib2):
                ic2 = 6 - ia - ib1 - ib2 - ic1
                if ic2 < 0: continue
                if ia + ib1 + ic1 < 3: continue
                test_L5_formula(Fraction(ia,6), Fraction(ib1,6), Fraction(ib2,6), Fraction(ic1,6), Fraction(ic2,6))
                cnt += 1
print(f"\nL=5 exact closed-form formula PASSED on all {cnt}/{cnt} grid points of JSS polytope!")
