from fractions import Fraction
import itertools

# 1. Test D_{4k}^{SC} for k=4 (n=16, 4-colorable!)
# Recall Lane 15 construction of D_{4k}^{SC}:
# k color classes I_0, ..., I_{k-1}, each of size 4?
# Actually let's check a 4-colorable oriented graph on 12 and 16 vertices with strong off-coloring structure:
# In Lane 17, an 8-vertex 4-colorable graph refuted all 42 fixed-coloring lifts!
# Let's test random + structured 4-colorable graphs on n=8..12 for Q_maxBip(D) vs ALL 42 fixed-coloring lifts!

def build_out2(n, out):
    out2 = [0]*n
    for v in range(n):
        c = (1 << v) | out[v]
        for u in range(n):
            if (out[v] >> u) & 1: c |= out[u]
        out2[v] = c
    return out2

def enum_kernels_induced(n, out, inn, sub):
    verts = [v for v in range(n) if (sub >> v) & 1]
    k = len(verts)
    if k == 0: return [0]
    adj = [0]*k; sub_out1 = [0]*k
    for i, u in enumerate(verts):
        sub_out1[i] = ((1 << u) | out[u]) & sub
        nb = (out[u] | inn[u]) & sub
        for j, v in enumerate(verts):
            if (nb >> v) & 1: adj[i] |= (1 << j)
    suf = [0]*(k+1)
    for i in range(k-1, -1, -1): suf[i] = suf[i+1] | sub_out1[i]
    res = []
    def dfs(idx, cur, cov, forb):
        if (cov | suf[idx]) != sub: return
        if idx == k:
            if cov == sub: res.append(cur)
            return
        if not ((forb >> idx) & 1):
            dfs(idx+1, cur | (1 << verts[idx]), cov | sub_out1[idx], forb | adj[idx])
        dfs(idx+1, cur, cov, forb)
    dfs(0, 0, 0, 0)
    return res

def is_bipartite_mask(n, out, inn, sub):
    col = {}
    for s in range(n):
        if ((sub >> s) & 1) and s not in col:
            col[s] = 0
            q = [s]
            while q:
                u = q.pop()
                nb = (out[u] | inn[u]) & sub
                for v in range(n):
                    if (nb >> v) & 1:
                        if v not in col:
                            col[v] = 1 - col[u]
                            q.append(v)
                        elif col[v] == col[u]:
                            return False
    return True

def compute_Q_maxBip(n, out, inn):
    out2 = build_out2(n, out)
    all_m = (1 << n) - 1
    N = 1 << n
    is_bip = bytearray(N)
    is_bip[0] = 1
    for mask in range(1, N):
        lsb = mask & -mask
        if not is_bip[mask ^ lsb]: continue
        if is_bipartite_mask(n, out, inn, mask): is_bip[mask] = 1
    qfam = set()
    max_bips = []
    for mask in range(1, N):
        if not is_bip[mask]: continue
        maximal = True
        for v in range(n):
            if not ((mask >> v) & 1) and is_bip[mask | (1 << v)]:
                maximal = False; break
        if not maximal: continue
        max_bips.append(mask)
        for k in enum_kernels_induced(n, out, inn, mask):
            cov = 0
            for u in range(n):
                if (k >> u) & 1: cov |= out2[u]
            if cov == all_m: qfam.add(k)
    return sorted(qfam), max_bips

# Check: Is Q_maxBip(D) ALWAYS nonempty on 4-colorable digraphs?
# Wait: what about on 5-colorable or general digraphs (like K_5 or T_5)?
# On T_5: maximal bipartite = edges (size 2). For any king u of T_5, u has an out-neighbor v, so {u,v} is maximal bipartite with 1-kernel {u}!
# What about a 4-colorable graph where EVERY vertex has an in-neighbor, can Q_maxBip(D) be strictly smaller than Q(D)?
import random
rng = random.Random(42)
strict_cnt = 0
empty_cnt = 0
for trial in range(100):
    n = 8
    col = [i % 4 for i in range(n)]
    out = [0]*n; inn = [0]*n
    for u in range(n):
        for v in range(u+1, n):
            if col[u] == col[v]: continue
            r = rng.random()
            if r < 0.4: out[u] |= (1<<v); inn[v] |= (1<<u)
            elif r < 0.8: out[v] |= (1<<u); inn[u] |= (1<<v)
    qmb, mb = compute_Q_maxBip(n, out, inn)
    # Compare with all QKs
    out2 = build_out2(n, out)
    all_m = (1 << n) - 1
    allq = []
    for mask in range(1, 1<<n):
        # check independent
        ok = True
        cov = 0
        for u in range(n):
            if (mask >> u) & 1:
                if out[u] & mask: ok = False; break
                cov |= out2[u]
        if ok and cov == all_m: allq.append(mask)
    if len(qmb) == 0: empty_cnt += 1
    if len(qmb) < len(allq): strict_cnt += 1
    if trial < 5:
        print(f"trial {trial}: |maxBip|={len(mb)}, |Q_maxBip|={len(qmb)}, |Q(D)|={len(allq)}")
print(f"100 random 4-col n=8: empty={empty_cnt}, strict_subset={strict_cnt}/100")
