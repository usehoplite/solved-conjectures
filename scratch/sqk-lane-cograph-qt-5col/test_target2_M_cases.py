import random

def out_cl(out, S):
    res = S
    m = S
    while m:
        b = m & -m
        u = b.bit_length() - 1
        m ^= b
        res |= out[u]
    return res

def all_qks_induced(n, out, mask):
    in_adj = [0]*n
    for u in range(n):
        if not ((mask >> u) & 1): continue
        for v in range(n):
            if ((mask >> v) & 1) and ((out[u] >> v) & 1):
                in_adj[v] |= (1 << u)
    reach2 = [0]*n
    for u in range(n):
        if not ((mask >> u) & 1): continue
        n1 = out[u] & mask
        n2 = (1 << u) | n1
        tmp = n1
        while tmp:
            b = tmp & -tmp
            w = b.bit_length() - 1
            tmp ^= b
            n2 |= (out[w] & mask)
        reach2[u] = n2
    qks = []
    def dfs(S, cand, n2m):
        if n2m == mask:
            qks.append(S)
        c = cand
        while c:
            b = c & -c
            u = b.bit_length() - 1
            c ^= b
            dfs(S | (1 << u), c & ~(out[u] | in_adj[u]), n2m | reach2[u])
    dfs(0, mask, 0)
    return qks

def random_cograph_undir(n, rng):
    if n == 1: return [0]
    k = rng.randint(1, n-1)
    g1 = random_cograph_undir(k, rng)
    g2 = random_cograph_undir(n-k, rng)
    join = rng.choice([True, False])
    adj = [0]*n
    for i in range(k): adj[i] = g1[i]
    for j in range(n-k): adj[k+j] = g2[j] << k
    if join:
        m1 = (1 << k) - 1
        m2 = ((1 << (n-k)) - 1) << k
        for i in range(k): adj[i] |= m2
        for j in range(k, n): adj[j] |= m1
    return adj

# Test 1: For random cograph D2 (and general digraph D2), pick ANY nonempty B* <= V(D2)
# containing NO source of D2. Does there ALWAYS exist Q* in Q(D2[B*]) and Q2 in Q(D2) with Q* & Q2 == 0?
rng = random.Random(42)
fails_cograph = 0
tested_cograph = 0
for _ in range(5000):
    n = rng.randint(3, 8)
    adj = random_cograph_undir(n, rng)
    out = [0]*n
    indeg = [0]*n
    for i in range(n):
        for j in range(i+1, n):
            if (adj[i] >> j) & 1:
                r = rng.random()
                if r < 0.45: out[i] |= 1<<j; indeg[j] += 1
                elif r < 0.9: out[j] |= 1<<i; indeg[i] += 1
                else: out[i] |= 1<<j; out[j] |= 1<<i; indeg[j] += 1; indeg[i] += 1
    non_src = [i for i in range(n) if indeg[i] > 0]
    if not non_src: continue
    # pick a random nonempty subset B* of non_src
    k = rng.randint(1, len(non_src))
    B = rng.sample(non_src, k)
    Bmask = sum(1 << u for u in B)
    tested_cograph += 1
    qB = all_qks_induced(n, out, Bmask)
    qD = all_qks_induced(n, out, (1 << n) - 1)
    ok = any((a & b) == 0 for a in qB for b in qD)
    if not ok:
        fails_cograph += 1
        if fails_cograph <= 3:
            print(f"FAIL Case 1 (cograph): n={n}, B={B}, qB={[bin(x) for x in qB]}, qD={[bin(x) for x in qD]}")
print(f"Case 1 (cograph D2, B* cap Z2 = empty): tested={tested_cograph}, fails={fails_cograph}")
