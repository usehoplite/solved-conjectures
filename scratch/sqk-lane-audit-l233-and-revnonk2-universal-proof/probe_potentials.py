import random

def dag_sources(n, out_adj, in_adj, mask):
    res = 0
    m = mask
    while m:
        v = (m & -m).bit_length() - 1
        m &= m - 1
        if (in_adj[v] & mask) == 0:
            res |= 1 << v
    return res

def nplus(out_adj, mask):
    res = 0
    m = mask
    while m:
        v = (m & -m).bit_length() - 1
        m &= m - 1
        res |= out_adj[v]
    return res

def dag_kernel(n, out_adj, in_adj, mask):
    rem = mask
    ker = 0
    while rem:
        s = dag_sources(n, out_adj, in_adj, rem)
        ker |= s
        rem &= ~(s | nplus(out_adj, s))
    return ker

def block_swap(n, in_adj, V1, s):
    all_m = (1 << n) - 1
    V2 = all_m ^ V1
    S = 0
    m = V1
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        if (in_adj[u] & V2) == (1 << s):
            S |= 1 << u
    return (V1 ^ S) | (1 << s)

def features(n, out_adj, in_adj, V1):
    all_m = (1 << n) - 1
    V2 = all_m ^ V1
    K1 = dag_kernel(n, out_adj, in_adj, V1)
    K2 = dag_kernel(n, out_adj, in_adj, V2)
    X = V2 & ~nplus(out_adj, V1)
    srcX = dag_sources(n, out_adj, in_adj, X)
    bad = K2 & srcX
    src1 = dag_sources(n, out_adj, in_adj, V1)
    src2 = dag_sources(n, out_adj, in_adj, V2)
    e11 = sum((out_adj[u] & V1).bit_count() for u in range(n) if (V1 >> u) & 1)
    e22 = sum((out_adj[u] & V2).bit_count() for u in range(n) if (V2 >> u) & 1)
    e12 = sum((out_adj[u] & V2).bit_count() for u in range(n) if (V1 >> u) & 1)
    e21 = sum((out_adj[u] & V1).bit_count() for u in range(n) if (V2 >> u) & 1)
    dom1 = (V2 & nplus(out_adj, V1)).bit_count()
    cov2 = sum(1 for u in range(n) if ((V1 >> u) & 1) and (in_adj[u] & V2).bit_count() >= 2)
    k2_dom1 = (K2 & nplus(out_adj, V1)).bit_count()
    return {
        '|V1|': V1.bit_count(),
        '|K1|': K1.bit_count(),
        '|K2|': K2.bit_count(),
        '|X|': X.bit_count(),
        '|bad|': bad.bit_count(),
        '|src1|': src1.bit_count(),
        '|src2|': src2.bit_count(),
        'e11': e11, 'e22': e22, 'e12': e12, 'e21': e21,
        'dom1': dom1, 'cov2': cov2, 'k2_dom1': k2_dom1,
        '|V1|+dom1': V1.bit_count() + dom1,
        '|V1|+|K2|': V1.bit_count() + K2.bit_count(),
    }

n = 16
arcs = [(0,1),(0,4),(0,5),(0,9),(0,10),(0,13),(1,3),(1,6),(1,9),(1,10),(1,11),(1,12),(1,13),(1,15),(2,11),(3,0),(3,10),(4,3),(4,6),(4,15),(5,1),(5,2),(5,4),(5,10),(5,11),(5,13),(6,7),(6,11),(6,12),(6,13),(6,14),(7,0),(7,1),(7,2),(7,4),(7,5),(7,11),(7,12),(8,5),(8,15),(9,7),(9,8),(10,8),(10,13),(11,8),(11,15),(12,2),(12,3),(12,9),(12,13),(13,7),(13,9),(14,1),(14,9),(14,12)]
out_adj = [0]*n; in_adj = [0]*n
for u, v in arcs:
    out_adj[u] |= 1 << v; in_adj[v] |= 1 << u

path = [163, 16545, 16769, 16776, 456]
print("=== n=16 oscillating path ===")
for i, v1 in enumerate(path):
    print(f"t={i}:", features(n, out_adj, in_adj, v1))

n12 = 12
arcs12 = [(0,2),(0,3),(0,5),(1,2),(1,4),(1,7),(1,10),(2,7),(3,2),(3,5),(3,7),(4,0),(4,2),(4,3),(4,8),(4,10),(5,7),(6,1),(6,3),(6,4),(6,5),(6,10),(7,8),(8,0),(8,3),(8,5),(8,6),(8,9),(8,10),(8,11),(9,1),(9,2),(9,4),(9,5),(9,10),(10,0),(10,2),(10,3),(10,5),(11,2),(11,4),(11,5)]
o12 = [0]*n12; i12 = [0]*n12
for u, v in arcs12:
    o12[u] |= 1 << v; i12[v] |= 1 << u
path12 = [63, 127, 2175, 2669, 301]
print("\n=== n=12 oscillating path ===")
for i, v1 in enumerate(path12):
    print(f"t={i}:", features(n12, o12, i12, v1))
