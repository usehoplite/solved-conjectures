import random
from fractions import Fraction

def kings_and_U(n, adj):
    U = []
    K = []
    full = (1 << n) - 1
    for u in range(n):
        reach = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            reach |= adj[v]
            m ^= lsb
        uncov = full ^ reach
        U.append(uncov)
        if uncov == 0:
            K.append(u)
    return K, U

def is_source_free(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def max_indep_size_le_2(n, adj):
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    for a in range(n):
        for b in range(a + 1, n):
            if (undir[a] >> b) & 1:
                continue
            for c in range(b + 1, n):
                if not ((undir[a] >> c) & 1) and not ((undir[b] >> c) & 1):
                    return False
    return True

def all_qks(n, adj):
    full = (1 << n) - 1
    reach2 = []
    for u in range(n):
        r = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            r |= adj[v]
            m ^= lsb
        reach2.append(r)
    qks = []
    for u in range(n):
        if reach2[u] == full:
            qks.append((u,))
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if (reach2[u] | reach2[v]) == full:
                qks.append((u, v))
    return qks

def check_dichotomy_32A(n, adj, S, vstar):
    # Outcome I: exists v*-avoiding QK Q 1-covering S
    # Outcome II: exists w in K(D) \ {v*} with NO arcs from S to w
    K, U = kings_and_U(n, adj)
    qks = all_qks(n, adj)
    for Q in qks:
        if vstar in Q:
            continue
        if all(any(q == b or ((adj[q] >> b) & 1) for q in Q) for b in S):
            return 1, Q
    for w in K:
        if w == vstar:
            continue
        if all(((adj[b] >> w) & 1) == 0 for b in S):
            return 2, w
    return 0, None

def gen_random_semicomp_b(rng, n, allow_digons=True):
    # Build an alpha<=2 digraph by starting with a clique on [0..b-1] and adding K vertices
    # Actually easiest: generate random tournament/semicomplete on n vertices, then delete a few edges
    # keeping alpha<=2 and B semicomplete.
    adj = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            r = rng.random()
            if allow_digons and r < 0.15:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
            elif r < 0.55:
                adj[u] |= (1 << v)
            elif r < 0.95:
                adj[v] |= (1 << u)
            # else non-edge (5%)
    if not is_source_free(n, adj) or not max_indep_size_le_2(n, adj):
        return None
    K, U = kings_and_U(n, adj)
    B = [v for v in range(n) if v not in K]
    if len(B) < 2:
        return None
    if not all(((adj[u] >> v) & 1) or ((adj[v] >> u) & 1) for u in B for v in B if u != v):
        return None
    return adj, K, B, U

rng = random.Random(201)
tested = 0
out1 = 0
out2 = 0
fail = 0
for _ in range(5000):
    n = rng.randint(6, 11)
    res = gen_random_semicomp_b(rng, n, allow_digons=True)
    if res is None:
        continue
    adj, K, B, U = res
    # Find any v* in cap_{b in S} U(b) for |S| >= 2
    for vstar in range(n):
        S = [b for b in B if (U[b] >> vstar) & 1]
        if len(S) >= 2:
            tested += 1
            code, wit = check_dichotomy_32A(n, adj, S, vstar)
            if code == 1:
                out1 += 1
            elif code == 2:
                out2 += 1
            else:
                fail += 1
            break
    if tested >= 200:
        break

print(f"Tested {tested} random common-v* semicomplete-B instances (with digons):")
print(f"  Outcome I (v*-avoiding QK 1-covers S): {out1}")
print(f"  Outcome II (v*-avoiding king w with no S->w arcs): {out2}")
print(f"  Failures of Repaired Dichotomy 3.2A': {fail}")
