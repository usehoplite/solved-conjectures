import random
from fractions import Fraction
from itertools import combinations

def is_indep(n, out, S):
    for u in S:
        if out[u] & S_mask(S):
            return False
    return True

def S_mask(S):
    m = 0
    for u in S: m |= (1 << u)
    return m

def all_qks(n, out):
    full = (1 << n) - 1
    in_adj = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    qks = []
    def dfs(S, cand, n2):
        if n2 == full:
            qks.append(S)
        c = cand
        while c:
            lsb = c & -c
            u = lsb.bit_length() - 1
            c ^= lsb
            cand2 = c & ~(out[u] | in_adj[u])
            # compute n2_new
            n1_u = out[u] | (1 << u)
            n2_u = n1_u
            tmp = out[u]
            while tmp:
                b = tmp & -tmp
                w = b.bit_length() - 1
                tmp ^= b
                n2_u |= out[w]
            dfs(S | (1 << u), cand2, n2 | n2_u)
    dfs(0, full, 0)
    return qks

def random_cograph_undir(n, rng):
    if n == 1:
        return [0]
    k = rng.randint(1, n - 1)
    g1 = random_cograph_undir(k, rng)
    g2 = random_cograph_undir(n - k, rng)
    join = rng.choice([True, False])
    adj = [0]*n
    for i in range(k):
        adj[i] = g1[i]
    for j in range(n - k):
        adj[k + j] = (g2[j] << k)
    if join:
        m1 = (1 << k) - 1
        m2 = ((1 << (n - k)) - 1) << k
        for i in range(k): adj[i] |= m2
        for j in range(k, n): adj[j] |= m1
    return adj

def random_source_free_join_no_V1_qk(rng):
    # Generate D = D1 v D2 where D1, D2 are cographs, D is source-free,
    # NO QK in V1, and D2 has sources!
    n1 = rng.randint(2, 6)
    n2 = rng.randint(2, 5)
    n = n1 + n2
    u1 = random_cograph_undir(n1, rng)
    # Make D2 disconnected with at least one source
    u2 = [0]*n2
    # random orientation of u1, u2, and join
    out = [0]*n
    for i in range(n1):
        for j in range(i+1, n1):
            if (u1[i] >> j) & 1:
                r = rng.random()
                if r < 0.45: out[i] |= (1 << j)
                elif r < 0.9: out[j] |= (1 << i)
                else: out[i] |= (1 << j); out[j] |= (1 << i)
    # D2: sometimes E_n2, sometimes disconnected cograph
    if rng.random() < 0.5:
        u2 = random_cograph_undir(n2, rng)
        for i in range(n2):
            for j in range(i+1, n2):
                if (u2[i] >> j) & 1:
                    r = rng.random()
                    if r < 0.45: out[n1+i] |= (1 << (n1+j))
                    elif r < 0.9: out[n1+j] |= (1 << (n1+i))
                    else: out[n1+i] |= (1 << (n1+j)); out[n1+j] |= (1 << (n1+i))
    # Join between V1 and V2
    for i in range(n1):
        for j in range(n1, n):
            r = rng.random()
            if r < 0.3: out[i] |= (1 << j)
            elif r < 0.9: out[j] |= (1 << i)
            else: out[i] |= (1 << j); out[j] |= (1 << i)
    # Check source-free
    indeg = [0]*n
    for i in range(n):
        for j in range(n):
            if (out[i] >> j) & 1: indeg[j] += 1
    if any(d == 0 for d in indeg):
        return None
    # Check D2 has sources
    indeg2 = [0]*n2
    for i in range(n2):
        for j in range(n2):
            if (out[n1+i] >> (n1+j)) & 1: indeg2[j] += 1
    if all(d > 0 for d in indeg2):
        return None
    qks = all_qks(n, out)
    m1 = (1 << n1) - 1
    qks1 = [q for q in qks if (q & m1) == q]
    if qks1:
        return None
    return (n1, n2, out, qks)

rng = random.Random(123)
found = 0
no_disjoint = 0
for _ in range(15000):
    res = random_source_free_join_no_V1_qk(rng)
    if res is None: continue
    found += 1
    n1, n2, out, qks = res
    # Check if there exists a disjoint pair of QKs in V2
    has_disj = False
    for i in range(len(qks)):
        for j in range(i+1, len(qks)):
            if (qks[i] & qks[j]) == 0:
                has_disj = True
                break
        if has_disj: break
    if not has_disj:
        no_disjoint += 1
        if no_disjoint <= 3:
            print(f"No disjoint QK pair! n1={n1}, n2={n2}, #qks={len(qks)}, qks={[bin(q>>n1) for q in qks]}")
print(f"Tested {found} source-free cograph joins (no V1 QK, D2 has sources): {no_disjoint} had NO disjoint QK pair.")
