import random

def eval_m1_eavg(n, out_mask, non_adj, w):
    W = sum(w)
    if W <= 0: return 1.0, 1.0, 1.0
    m1 = 0.0
    for v in range(n):
        mask = (1 << v) | out_mask[v]
        cov = 0.0
        for u in range(n):
            if (mask >> u) & 1: cov += w[u]
        if cov / W > m1: m1 = cov / W
    esum = 0.0
    ecov = 0.0
    m2 = 0.0
    for x in range(n):
        for y in range(x + 1, n):
            if (non_adj[x] >> y) & 1:
                wt = w[x] * w[y]
                if wt == 0: continue
                mask = (1 << x) | (1 << y) | out_mask[x] | out_mask[y]
                cov = 0.0
                for u in range(n):
                    if (mask >> u) & 1: cov += w[u]
                c = cov / W
                if c > m2: m2 = c
                esum += wt
                ecov += wt * c
    eavg = ecov / esum if esum > 1e-15 else 1.0
    return m1, eavg, m2

def test_non_adj(name, n, edges, trials=60):
    rng = random.Random(777)
    non_adj = [0] * n
    for u, v in edges:
        non_adj[u] |= (1 << v)
        non_adj[v] |= (1 << u)
    # verify triangle-free
    for u, v in edges:
        assert (non_adj[u] & non_adj[v]) == 0, f"{name} not triangle-free!"
    best_obj = 1.0
    best_m1m2 = 1.0
    best_info = None
    for t in range(trials):
        out_mask = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if (non_adj[i] >> j) & 1: continue
                if rng.randint(0, 1): out_mask[i] |= (1 << j)
                else: out_mask[j] |= (1 << i)
        w = [rng.random() for _ in range(n)]
        m1, eavg, m2 = eval_m1_eavg(n, out_mask, non_adj, w)
        obj = max(m1, eavg)
        for st in range(300):
            if st % 2 == 0:
                i = rng.randrange(n)
                old = w[i]
                w[i] = max(0.0, w[i] + rng.uniform(-0.3, 0.3))
                nm1, neavg, nm2 = eval_m1_eavg(n, out_mask, non_adj, w)
                nobj = max(nm1, neavg)
                if nobj <= obj:
                    m1, eavg, m2, obj = nm1, neavg, nm2, nobj
                else:
                    w[i] = old
            else:
                u = rng.randrange(n); v = rng.randrange(n)
                if u == v or ((non_adj[u] >> v) & 1): continue
                uv = (out_mask[u] >> v) & 1
                if uv: out_mask[u] &= ~(1 << v); out_mask[v] |= (1 << u)
                else: out_mask[v] &= ~(1 << u); out_mask[u] |= (1 << v)
                nm1, neavg, nm2 = eval_m1_eavg(n, out_mask, non_adj, w)
                nobj = max(nm1, neavg)
                if nobj <= obj:
                    m1, eavg, m2, obj = nm1, neavg, nm2, nobj
                else:
                    if uv: out_mask[v] &= ~(1 << u); out_mask[u] |= (1 << v)
                    else: out_mask[u] &= ~(1 << v); out_mask[v] |= (1 << u)
        if obj < best_obj:
            best_obj = obj
            best_info = (m1, eavg, m2)
        if max(m1, m2) < best_m1m2:
            best_m1m2 = max(m1, m2)
    print(f"{name:22s} (n={n:2d}): min max(M1,E_avg)={best_obj:.5f} (M1={best_info[0]:.4f}, E_avg={best_info[1]:.4f}, M2={best_info[2]:.4f})")

# 1. C5
test_non_adj("C5", 5, [(i, (i+1)%5) for i in range(5)])
# 2. C5 blowup (3 per bag = 15)
c5_3 = []
for b in range(5):
    for i in range(3):
        for j in range(3):
            c5_3.append((3*b+i, 3*((b+1)%5)+j))
test_non_adj("C5_blowup_3", 15, c5_3, trials=30)
# 3. Petersen graph (n=10, 3-regular triangle-free!)
pet = [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)]
test_non_adj("Petersen", 10, pet)
# 4. K_{3,3} + 3-cycle (n=9)
k33_3 = [(i, 3+j) for i in range(3) for j in range(3)]
test_non_adj("K33_plus_3", 9, k33_3)
# 5. K_{4,4} (n=8)
test_non_adj("K44", 8, [(i, 4+j) for i in range(4) for j in range(4)])
# 6. K_{5,5} (n=10)
test_non_adj("K55", 10, [(i, 5+j) for i in range(5) for j in range(5)])
# 7. Two disjoint K_{3,3} (n=12)
two_k33 = [(i, 3+j) for i in range(3) for j in range(3)] + [(6+i, 9+j) for i in range(3) for j in range(3)]
test_non_adj("2xK33", 12, two_k33, trials=40)
# 8. Grötzsch graph (n=11, triangle-free, chi=4!)
grot = [(0,1),(1,2),(2,3),(3,4),(4,0)] + [(i, 5+(i+1)%5) for i in range(5)] + [(i, 5+(i+4)%5) for i in range(5)] + [(10, 5+i) for i in range(5)]
test_non_adj("Grotzsch", 11, grot)
