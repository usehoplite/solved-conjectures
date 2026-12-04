import random
from fractions import Fraction

def out_cl(out, S):
    res = S
    m = S
    while m:
        b = m & -m
        u = b.bit_length() - 1
        m ^= b
        res |= out[u]
    return res

def all_qks_in_mask(n, out, mask):
    full = (1 << n) - 1
    in_adj = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: in_adj[v] |= (1 << u)
    reach2 = [(1 << u) | out[u] | out_cl(out, out[u]) for u in range(n)]
    qks = []
    def dfs(S, cand, n2m):
        if n2m == full:
            qks.append(S)
        c = cand
        while c:
            b = c & -c
            u = b.bit_length() - 1
            c ^= b
            dfs(S | (1 << u), c & ~(out[u] | in_adj[u]), n2m | reach2[u])
    dfs(0, mask, 0)
    return qks

def test_D2_type(name, n2, d2_arcs):
    rng = random.Random(42)
    valid = 0
    no_disj = 0
    has_q2_not_in_D = 0
    for trial in range(15000):
        n1 = rng.randint(4, 6)
        n = n1 + n2
        out = [0]*n
        for u, v in d2_arcs:
            out[n1+u] |= 1 << (n1+v)
        for i in range(n1):
            for j in range(i+1, n1):
                if rng.random() < 0.7:
                    if rng.random() < 0.5: out[i] |= 1<<j
                    else: out[j] |= 1<<i
        for i in range(n1):
            for j in range(n1, n):
                if rng.random() < 0.3: out[i] |= 1<<j
                else: out[j] |= 1<<i
        # check sf
        indeg = [0]*n
        for u in range(n):
            for v in range(n):
                if (out[u] >> v) & 1: indeg[v] += 1
        if any(d == 0 for d in indeg): continue
        if all_qks_in_mask(n, out, (1 << n1) - 1): continue
        valid += 1
        m2 = ((1 << n2) - 1) << n1
        qks = all_qks_in_mask(n, out, m2)
        disj = any((q1 & q2) == 0 for i, q1 in enumerate(qks) for q2 in qks[i+1:])
        if not disj:
            no_disj += 1
            if no_disj <= 2:
                print(f"  [{name}] NO DISJOINT PAIR! n1={n1}, #qks={len(qks)}, qks={[bin(q>>n1) for q in qks]}")
    print(f"[{name}] valid={valid}, no_disj={no_disj}")

test_D2_type("P2 U K1", 3, [(0, 1)])
test_D2_type("P2 U P2", 4, [(0, 1), (2, 3)])
test_D2_type("K1 U C3", 4, [(1, 2), (2, 3), (3, 1)])
test_D2_type("(K1 v C3) U K1", 5, [(0,1),(0,2),(0,3),(1,2),(2,3),(3,1)])
test_D2_type("P3 U K1", 4, [(0, 1), (1, 2)])
