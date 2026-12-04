#!/usr/bin/env python3
import random

def is_connected(n, adj, skip=set()):
    verts = [v for v in range(n) if v not in skip]
    if not verts: return True
    undir = [0]*n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                undir[u] |= (1<<v); undir[v] |= (1<<u)
    seen = {verts[0]}
    st = [verts[0]]
    while st:
        u = st.pop()
        for v in verts:
            if v not in seen and ((undir[u] >> v) & 1):
                seen.add(v); st.append(v)
    return len(seen) == len(verts)

def is_2conn(n, adj):
    if not is_connected(n, adj): return False
    for v in range(n):
        if not is_connected(n, adj, {v}): return False
    return True

def is_sym(n, adj):
    for u in range(n):
        for v in range(n):
            if ((adj[u]>>v)&1) != ((adj[v]>>u)&1): return False
    return True

def has_triple(n, adj):
    in_adj = [0]*n
    for u in range(n):
        for v in range(n):
            if (adj[u]>>v)&1: in_adj[v] |= (1<<u)
    for r in range(n):
        for mask in (in_adj[r], adj[r]):
            nb = [v for v in range(n) if (mask>>v)&1]
            if len(nb) != 2: continue
            x, y = nb
            if ((adj[x]>>y)&1) and ((adj[y]>>x)&1): continue
            if is_connected(n, adj, {x, y}):
                return True
    return False

def gen_2reg(n, allow_digons):
    for _ in range(200):
        p1 = list(range(n)); p2 = list(range(n))
        random.shuffle(p1); random.shuffle(p2)
        ok = True; adj = [0]*n
        for i in range(n):
            if p1[i]==i or p2[i]==i or p1[i]==p2[i]: ok=False; break
            adj[i] = (1<<p1[i]) | (1<<p2[i])
        if not ok: continue
        if not allow_digons:
            for i in range(n):
                for j in range(i+1,n):
                    if ((adj[i]>>j)&1) and ((adj[j]>>i)&1): ok=False; break
                if not ok: break
        if ok: return adj
    return None

random.seed(999)
fails = 0; tested = 0
for allow_digons in [False, True]:
    for n in range(4, 12):
        for _ in range(150):
            adj = gen_2reg(n, allow_digons)
            if adj is None: continue
            if not is_2conn(n, adj) or is_sym(n, adj): continue
            tested += 1
            if not has_triple(n, adj):
                fails += 1
                if fails <= 5:
                    print("NO TRIPLE:", allow_digons, n, adj)
print(f"tested={tested}, fails={fails}")
