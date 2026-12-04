import random
from itertools import combinations

def bipartite_out_kernel(n, out, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    if not verts: return 0
    adj = [out[v] & mask for v in range(n)]
    in_m = [0] * n
    for u in verts:
        t = adj[u]
        while t:
            v = (t & -t).bit_length() - 1; t &= t - 1
            in_m[v] |= (1 << u)
    undir = [adj[v] | in_m[v] for v in range(n)]
    def dfs(K, cand, dom):
        uncov = mask & ~dom
        if uncov == 0: return K
        bu, bc = -1, 100
        t = uncov
        while t:
            u = (t & -t).bit_length() - 1; t &= t - 1
            c = (cand & (in_m[u] | (1 << u))).bit_count()
            if c == 0: return None
            if c < bc: bc, bu = c, u
        opts = cand & (in_m[bu] | (1 << bu))
        while opts:
            v = (opts & -opts).bit_length() - 1; opts &= opts - 1
            res = dfs(K | (1 << v), cand & ~undir[v] & ~(1 << v), dom | (1 << v) | adj[v])
            if res is not None: return res
            cand &= ~(1 << v)
        return None
    return dfs(0, mask, 0)

def closed_out1(out, S):
    d = S; t = S
    while t:
        v = (t & -t).bit_length() - 1; t &= t - 1
        d |= out[v]
    return d

def nested_pairsplit_count(n, out, cmask):
    all_m = (1 << n) - 1
    covs = set()
    for a, b in combinations(range(5), 2):
        rem = [x for x in range(5) if x not in (a, b)]
        A = cmask[a] | cmask[b]
        R1 = all_m & ~closed_out1(out, A)
        for c, d in combinations(rem, 2):
            B = R1 & (cmask[c] | cmask[d])
            R2 = R1 & ~closed_out1(out, B)
            T2 = R2
            B_prime = B & ~closed_out1(out, T2)
            K_B = bipartite_out_kernel(n, out, B_prime)
            T1 = T2 | K_B
            A_prime = A & ~closed_out1(out, T1)
            K_A = bipartite_out_kernel(n, out, A_prime)
            S = T1 | K_A
            covs.add(closed_out1(out, S))
    covs = list(covs)
    cnt = 0
    for i in range(len(covs)):
        for j in range(i, len(covs)):
            if (covs[i] | covs[j]) == all_m: cnt += 1
    return cnt, len(covs)

rng = random.Random(2026)
for n in [9, 10, 12]:
    fails = 0
    min_cnt = 10**9
    for rep in range(30):
        out = [0] * n
        cmask = [0] * 5
        for i in range(n): cmask[i % 5] |= (1 << i)
        pairs = [(i, j) for i in range(n) for j in range(i+1, n) if (i % 5) != (j % 5)]
        for u, v in pairs:
            if rng.random() < 0.5: out[u] |= (1 << v)
            else: out[v] |= (1 << u)
        cur, _ = nested_pairsplit_count(n, out, cmask)
        min_cnt = min(min_cnt, cur)
        if cur == 0: fails += 1; continue
        for st in range(150):
            u, v = rng.choice(pairs)
            uv = bool((out[u] >> v) & 1)
            if uv: out[u] &= ~(1 << v); out[v] |= (1 << u)
            else: out[v] &= ~(1 << u); out[u] |= (1 << v)
            nxt, _ = nested_pairsplit_count(n, out, cmask)
            min_cnt = min(min_cnt, nxt)
            if nxt == 0:
                fails += 1
                print(f"  FOUND nested-Lemma-B Pair-Split FAILURE at n={n}!")
                break
            if nxt <= cur or rng.random() < 0.05:
                cur = nxt
            else:
                if uv: out[v] &= ~(1 << u); out[u] |= (1 << v)
                else: out[u] &= ~(1 << v); out[v] |= (1 << u)
    print(f"n={n}: nested-Lemma-B Pair-Split fails={fails}/30, min_pairs={min_cnt}")
