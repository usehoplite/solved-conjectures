import random
from fractions import Fraction

def eval_tv(n, adj, non_adj, w, a=1.0, b=2.0):
    W = sum(w)
    if W <= 0: return 1.0
    B = []
    for u in range(n):
        r = {u} | adj[u]
        for x in adj[u]: r |= adj[x]
        B.append(set(range(n)) - r)
    Sok = [u for u in range(n) if not B[u]]
    T = [u for u in range(n) if B[u]]
    M_QK = {u: [m for m in non_adj[u] if not (B[u] & B[m])] for u in T}
    total_lam = 0.0
    total_cov = 0.0
    for x in Sok:
        lam = a * W * w[x]
        cov = sum(w[v] for v in ({x} | adj[x]))
        total_lam += lam
        total_cov += lam * cov
    for u in T:
        ms = M_QK[u]
        if ms:
            lam = a * W * w[u] / len(ms)
            for m in ms:
                cov = sum(w[v] for v in ({u, m} | adj[u] | adj[m]))
                total_lam += lam
                total_cov += lam * cov
        else:
            bs = [x for x in B[u] if not B[x]]
            if bs:
                lam = a * W * w[u] / len(bs)
                for x in bs:
                    cov = sum(w[v] for v in ({x} | adj[x]))
                    total_lam += lam
                    total_cov += lam * cov
    for x in range(n):
        for y in non_adj[x]:
            if y > x and not (B[x] & B[y]):
                lam = b * w[x] * w[y]
                cov = sum(w[v] for v in ({x, y} | adj[x] | adj[y]))
                total_lam += lam
                total_cov += lam * cov
    if total_lam == 0: return 0.0
    return (total_cov / total_lam) / W

print("=== Testing K_{3,3} + dominating z (z -> X u Y) ===")
n = 7
adj = [set() for _ in range(n)]
non_adj = [set() for _ in range(n)]
for x in [0,1,2]:
    for y in [3,4,5]:
        non_adj[x].add(y); non_adj[y].add(x)
for (u,v) in [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]:
    adj[u].add(v)
for v in range(6):
    adj[6].add(v)

for a, b in [(1.0, 0.0), (1.0, 1.0), (1.0, 2.0), (1.0, 3.0), (1.0, 4.0), (0.0, 1.0)]:
    min_val = 1.0
    best_w = None
    for wx in [0, 1, 2, 3, 4]:
        for wy in [0, 1, 2, 3, 4]:
            for wz in [0, 1, 2, 3, 4, 6, 8, 12]:
                w = [wx]*3 + [wy]*3 + [wz]
                if sum(w) == 0: continue
                val = eval_tv(n, adj, non_adj, w, a, b)
                if val < min_val:
                    min_val = val
                    best_w = (wx, wy, wz)
    print(f"a={a} b={b}: min_cov={min_val:.6f} at (wx,wy,wz)={best_w}")
