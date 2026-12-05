import random
from fractions import Fraction

def n1_mask(adj, Q):
    m = Q
    x = Q
    while x:
        b = x & -x
        v = b.bit_length() - 1
        m |= adj[v]
        x ^= b
    return m

def n2_mask(adj, Q):
    m1 = n1_mask(adj, Q)
    m2 = m1
    x = m1 ^ Q
    while x:
        b = x & -x
        v = b.bit_length() - 1
        m2 |= adj[v]
        x ^= b
    return m2

def is_indep(adj, Q):
    x = Q
    while x:
        b = x & -x
        v = b.bit_length() - 1
        if adj[v] & Q:
            return False
        x ^= b
    return True

def all_qks(adj, n):
    full = (1 << n) - 1
    qks = []
    def bt(v, cur, forbid):
        if v == n:
            if cur and n2_mask(adj, cur) == full:
                qks.append(cur)
            return
        bt(v + 1, cur, forbid)
        if not ((forbid >> v) & 1):
            nf = forbid | adj[v]
            for u in range(v + 1, n):
                if (adj[u] >> v) & 1:
                    nf |= 1 << u
            bt(v + 1, cur | (1 << v), nf)
    bt(0, 0, 0)
    return qks

def has_strong_p(adj, n):
    full = (1 << n) - 1
    qks = all_qks(adj, n)
    cov1 = [n1_mask(adj, q) for q in qks]
    for i in range(len(qks)):
        qi, c1 = qks[i], cov1[i]
        for j in range(i + 1, len(qks)):
            if (qi & qks[j]) == 0 and (c1 | cov1[j]) == full:
                return (qi, qks[j])
    return None

def test_thm2b():
    rng = random.Random(42)
    min_ratio = Fraction(10, 1)
    fails = 0
    tested = 0
    for _ in range(600):
        n = rng.randint(4, 10)
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.45:
                    adj[i] |= 1 << j
                elif r < 0.90:
                    adj[j] |= 1 << i
                else:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        if any(not any((adj[u] >> v) & 1 for u in range(n)) for v in range(n)):
            continue
        p = [0] + [rng.choice([0, 1, 2, 5, 10]) for _ in range(n - 1)]
        tot = sum(p)
        if tot == 0:
            continue
        full = (1 << n) - 1
        best_av = -1
        best_hit = -1
        for v in range(n):
            n1 = (1 << v) | adj[v]
            n2 = n2_mask(adj, 1 << v)
            if n2 == full:
                cov = sum(p[u] for u in range(1, n) if (n1 >> u) & 1)
                if v == 0:
                    best_hit = max(best_hit, cov)
                else:
                    best_av = max(best_av, cov)
        val = max(2 * best_av, best_av + best_hit if best_hit >= 0 else -1)
        tested += 1
        ratio = Fraction(val, tot)
        if ratio < min_ratio:
            min_ratio = ratio
        if val < tot:
            fails += 1
    print(f"[Thm 2.B] tested={tested}, fails={fails}, min_ratio={min_ratio}")

def paley7():
    adj = [0] * 7
    qr = {1, 2, 4}
    for i in range(7):
        for j in range(7):
            if (j - i) % 7 in qr:
                adj[i] |= 1 << j
    return adj

def find_w9_witnesses():
    p7 = paley7()
    print(f"[P7] has_strong_p={has_strong_p(p7, 7) is not None}")
    rng = random.Random(123)
    found_dp1_ori = None
    found_dm1_ori = None
    found_dm1_dig = None
    for trial in range(400):
        adj8 = list(p7) + [0]
        for u in range(7):
            r = rng.random()
            if r < 0.4:
                adj8[7] |= 1 << u
            elif r < 0.8:
                adj8[u] |= 1 << 7
        if any(not any((adj8[u] >> v) & 1 for u in range(8)) for v in range(8)):
            continue
        if has_strong_p(adj8, 8) is None:
            continue
        if found_dp1_ori is None:
            for t in range(30):
                adj9 = list(adj8) + [0]
                u = rng.randrange(8)
                adj9[8] = 1 << u
                for w in range(8):
                    if w != u and rng.random() < 0.4:
                        adj9[w] |= 1 << 8
                if not any((adj9[w] >> 8) & 1 for w in range(8)):
                    continue
                if has_strong_p(adj9, 9) is None:
                    found_dp1_ori = (adj9, u)
                    break
        if found_dm1_ori is None:
            for t in range(30):
                adj9 = list(adj8) + [0]
                u = rng.randrange(8)
                adj9[u] |= 1 << 8
                for w in range(8):
                    if w != u and rng.random() < 0.4:
                        adj9[8] |= 1 << w
                if has_strong_p(adj9, 9) is None:
                    found_dm1_ori = (adj9, u)
                    break
        if found_dm1_dig is None:
            for t in range(30):
                adj9 = list(adj8) + [0]
                u = rng.randrange(8)
                adj9[u] |= 1 << 8
                adj9[8] |= 1 << u
                for w in range(8):
                    if w != u and rng.random() < 0.4:
                        adj9[8] |= 1 << w
                if has_strong_p(adj9, 9) is None:
                    found_dm1_dig = (adj9, u)
                    break
        if found_dp1_ori and found_dm1_ori and found_dm1_dig:
            break
    print(f"[W9] dp1_ori={found_dp1_ori is not None}, dm1_ori={found_dm1_ori is not None}, dm1_dig={found_dm1_dig is not None}")
    if found_dp1_ori: print("  dp1_ori:", found_dp1_ori)
    if found_dm1_ori: print("  dm1_ori:", found_dm1_ori)
    if found_dm1_dig: print("  dm1_dig:", found_dm1_dig)

def test_frac_sp_lift():
    rng = random.Random(999)
    worst = Fraction(0, 1)
    worst_ex = None
    for _ in range(500):
        ns = rng.randint(2, 7)
        v1 = set(range(ns // 2))
        v2 = set(range(ns // 2, ns))
        adj = [0] * ns
        for i in range(ns):
            for j in range(ns):
                if i == j: continue
                if (i in v1 and j in v1) or (i in v2 and j in v2):
                    if i < j and rng.random() < 0.5:
                        adj[i] |= 1 << j
                else:
                    if rng.random() < 0.35:
                        adj[i] |= 1 << j
        srcs = [u for u in range(ns) if not any((adj[w] >> u) & 1 for w in range(ns))]
        u0_mask = 0
        for u in srcs:
            u0_mask |= 1 << u
        for u in range(ns):
            if rng.random() < 0.25:
                u0_mask |= 1 << u
        full = (1 << ns) - 1
        m_all = ns + 1
        m_cov = ns + 1
        for mask in range(1 << ns):
            if not is_indep(adj, mask):
                continue
            n2 = n2_mask(adj, mask)
            sz = mask.bit_count()
            if n2 == full and sz < m_all:
                m_all = sz
            if (n2 | u0_mask) == full and sz < m_cov:
                m_cov = sz
        avg = Fraction(m_all + m_cov, 2)
        ratio = avg / ns
        if ratio > worst:
            worst = ratio
            worst_ex = (ns, adj, u0_mask, m_all, m_cov)
    print(f"[Frac-SP Lift Probe] worst avg/|S| = {worst}, ex = {worst_ex}")

test_thm2b()
find_w9_witnesses()
test_frac_sp_lift()
