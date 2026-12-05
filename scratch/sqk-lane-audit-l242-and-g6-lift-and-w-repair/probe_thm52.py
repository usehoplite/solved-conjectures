import random
from fractions import Fraction

def n1_mask(adj, Q):
    m = Q
    x = Q
    while x:
        b = x & -x
        m |= adj[b.bit_length() - 1]
        x ^= b
    return m

def n2_mask(adj, Q):
    m1 = n1_mask(adj, Q)
    m2 = m1
    x = m1 ^ Q
    while x:
        b = x & -x
        m2 |= adj[b.bit_length() - 1]
        x ^= b
    return m2

def is_indep(adj, Q):
    x = Q
    while x:
        b = x & -x
        if adj[b.bit_length() - 1] & Q:
            return False
        x ^= b
    return True

def source_kernel_dag(adj, mask):
    rem = mask
    K = 0
    while rem:
        srcs = 0
        x = rem
        while x:
            b = x & -x
            v = b.bit_length() - 1
            has_in = False
            y = rem
            while y:
                by = y & -y
                if (adj[by.bit_length() - 1] >> v) & 1:
                    has_in = True; break
                y ^= by
            if not has_in:
                srcs |= b
            x ^= b
        K |= srcs
        rem &= ~n1_mask(adj, srcs)
    return K

# Build G6* + R(Q) and run Theorem B to get (Q1'', Q2'') where a2 -> src(R(Q))!
def g6_pair_on_rem(adj_S, rem_mask, V1_S, V2_S):
    if rem_mask == 0:
        return 0, 0
    verts = [v for v in range(len(adj_S)) if (rem_mask >> v) & 1]
    m = len(verts)
    idx = {v: i + 6 for i, v in enumerate(verts)}
    n = m + 6
    adj = [0] * n
    # G6*: V2={0:h1, 1:a1, 2:b1}, V1={3:h2, 4:a2, 5:b2}
    for u, v in [(0,1),(0,2),(3,4),(3,5),(5,0),(5,1),(4,2),(2,3),(1,4),(2,5)]:
        adj[u] |= 1 << v
    # Add arcs inside rem_mask
    for v in verts:
        iv = idx[v]
        for u in verts:
            if (adj_S[v] >> u) & 1:
                adj[iv] |= 1 << idx[u]
    # Find sources of rem_mask, add a2 (4) -> u
    for v in verts:
        has_in = any((adj_S[w] >> v) & 1 for w in verts)
        if not has_in:
            adj[4] |= 1 << idx[v]
    # Initial 2-dicoloring: V1 = {3,4,5} U (V1_S cap rem), V2 = {0,1,2} U (V2_S cap rem)
    V1 = (1<<3)|(1<<4)|(1<<5)
    V2 = (1<<0)|(1<<1)|(1<<2)
    for v in verts:
        if (V1_S >> v) & 1:
            V1 |= 1 << idx[v]
        else:
            V2 |= 1 << idx[v]
    # CIC init
    changed = True
    while changed:
        changed = False
        x = V1
        while x:
            b = x & -x
            v = b.bit_length() - 1
            if not any((adj[u] >> v) & 1 for u in range(n) if (V2 >> u) & 1):
                V1 ^= b
                V2 |= b
                changed = True
            x ^= b
    # Theorem B loop
    while True:
        K2 = source_kernel_dag(adj, V2)
        X = V2 & ~n1_mask(adj, V1)
        P = 0
        x = K2 & X
        while x:
            b = x & -x
            v = b.bit_length() - 1
            if not any((adj[u] >> v) & 1 for u in range(n) if (X >> u) & 1):
                P |= b
            x ^= b
        if P == 0:
            Q1 = K2
            Q2 = source_kernel_dag(adj, V1 | (X & ~K2))
            # map back to S
            q1_s = 0
            q2_s = 0
            for v in verts:
                if (Q1 >> idx[v]) & 1: q1_s |= 1 << v
                if (Q2 >> idx[v]) & 1: q2_s |= 1 << v
            return q1_s, q2_s
        S_set = 0
        x = V1
        while x:
            b = x & -x
            v = b.bit_length() - 1
            ok = True
            y = V2
            while y:
                by = y & -y
                if (adj[by.bit_length() - 1] >> v) & 1 and not (P & by):
                    ok = False; break
                y ^= by
            if ok:
                S_set |= b
            x ^= b
        V1 = (V1 & ~S_set) | P
        V2 = (V2 & ~P) | S_set

def test_constructive_bound():
    rng = random.Random(202605)
    pairs = [0b0011, 0b0101, 0b0110, 0b1001, 0b1010, 0b1100]
    worst_alg = Fraction(0, 1)
    worst_opt = Fraction(0, 1)
    worst_alg_ex = None
    worst_opt_ex = None
    for trial in range(1500):
        ns = rng.randint(2, 8)
        k1 = rng.randint(0, ns)
        V1_S = (1 << k1) - 1
        V2_S = ((1 << ns) - 1) ^ V1_S
        adj = [0] * ns
        p_in = rng.choice([0.0, 0.2, 0.5, 0.8])
        p_cr = rng.choice([0.0, 0.1, 0.3, 0.6])
        for i in range(ns):
            for j in range(ns):
                if i == j: continue
                same = (((V1_S >> i) & 1) == ((V1_S >> j) & 1))
                if same:
                    if i < j and rng.random() < p_in:
                        adj[i] |= 1 << j
                else:
                    if rng.random() < p_cr:
                        adj[i] |= 1 << j
        # Assign each source of S a 2-of-4 state coverage mask (worst case: A(Q)=0, Pr[B(Q)]=1/2, Pr[C(Q)]=1/2!)
        srcs = [u for u in range(ns) if not any((adj[w] >> u) & 1 for w in range(ns))]
        cov_states = [0] * 4
        for u in srcs:
            p = rng.choice(pairs)
            for r in range(4):
                if (p >> r) & 1:
                    cov_states[r] |= 1 << u
        full = (1 << ns) - 1
        # 1. Constructive algorithm: F(Q) + min(|Q1''|, |Q2''|)
        alg_sizes = []
        for r in range(4):
            F = 0
            for u in srcs:
                if not ((cov_states[r] >> u) & 1):
                    F |= 1 << u
            rem = full & ~n1_mask(adj, F)
            q1, q2 = g6_pair_on_rem(adj, rem, V1_S, V2_S)
            # verify both F|q1 and F|q2 are valid QKs (with cov_states[r] 2-covered)
            assert is_indep(adj, F | q1) and (n2_mask(adj, F | q1) | cov_states[r]) == full
            assert is_indep(adj, F | q2) and (n2_mask(adj, F | q2) | cov_states[r]) == full
            alg_sizes.append(F.bit_count() + min(q1.bit_count(), q2.bit_count()))
        alg_ratio = Fraction(sum(alg_sizes), 4 * ns)
        if alg_ratio > worst_alg:
            worst_alg = alg_ratio
            worst_alg_ex = (ns, adj, cov_states, alg_sizes)
        # 2. Exact optimal per-state min
        mins = [ns + 1] * 4
        for mask in range(1 << ns):
            if not is_indep(adj, mask): continue
            n2 = n2_mask(adj, mask)
            sz = mask.bit_count()
            for r in range(4):
                if (n2 | cov_states[r]) == full and sz < mins[r]:
                    mins[r] = sz
        opt_ratio = Fraction(sum(mins), 4 * ns)
        if opt_ratio > worst_opt:
            worst_opt = opt_ratio
            worst_opt_ex = (ns, adj, cov_states, mins)
    print(f"[Thm 5.2 Constructive] worst_alg = {worst_alg}, ex = {worst_alg_ex}")
    print(f"[Thm 5.2 Exact Opt]    worst_opt = {worst_opt}, ex = {worst_opt_ex}")

test_constructive_bound()
