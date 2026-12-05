import random
from fractions import Fraction

def get_qks_alpha2(n, out_adj):
    # For alpha <= 2, every independent set has size 1 or 2
    qks = []
    # size 1
    for u in range(n):
        n1 = {u} | out_adj[u]
        n2 = set(n1)
        for x in n1:
            n2 |= out_adj[x]
        if len(n2) == n:
            qks.append((u,))
    # size 2
    for u in range(n):
        for v in range(u+1, n):
            if v in out_adj[u] or u in out_adj[v]:
                continue
            n1 = {u, v} | out_adj[u] | out_adj[v]
            n2 = set(n1)
            for x in n1:
                n2 |= out_adj[x]
            if len(n2) == n:
                qks.append((u, v))
    return qks

def min_cov_mwu(n, out_adj, qks, iters=500):
    m = len(qks)
    if m == 0:
        return 0.0
    covs = []
    for q in qks:
        n1 = set(q)
        for u in q:
            n1 |= out_adj[u]
        covs.append(n1)
    w = [1.0 / n] * n
    p_sum = [0.0] * m
    eta = 0.25
    for _ in range(iters):
        best_j = 0
        best_val = -1.0
        for j, n1 in enumerate(covs):
            val = sum(w[i] for i in n1)
            if val > best_val:
                best_val = val
                best_j = j
        p_sum[best_j] += 1.0
        n1 = covs[best_j]
        s = 0.0
        for i in range(n):
            if i in n1:
                w[i] *= (1.0 - eta)
            s += w[i]
        for i in range(n):
            w[i] /= s
    v_cov = [0.0] * n
    for j, cnt in enumerate(p_sum):
        if cnt > 0:
            prob = cnt / iters
            for i in covs[j]:
                v_cov[i] += prob
    return min(v_cov)

def random_alpha2(n, rng, digon_p=0.1, nonedge_p=0.25):
    # Start with a tournament, then randomly delete edges while keeping alpha <= 2
    out_adj = [set() for _ in range(n)]
    undir = [[True]*n for _ in range(n)]
    for i in range(n): undir[i][i] = False
    edges = [(i, j) for i in range(n) for j in range(i+1, n)]
    rng.shuffle(edges)
    for u, v in edges:
        if rng.random() < nonedge_p:
            # check if deleting (u,v) creates a K3 in complement (indep set of size 3)
            ok = True
            for w in range(n):
                if w != u and w != v and (not undir[u][w]) and (not undir[v][w]):
                    ok = False
                    break
            if ok:
                undir[u][v] = undir[v][u] = False
    for u in range(n):
        for v in range(u+1, n):
            if undir[u][v]:
                r = rng.random()
                if r < digon_p:
                    out_adj[u].add(v); out_adj[v].add(u)
                elif r < digon_p + (1 - digon_p)/2:
                    out_adj[u].add(v)
                else:
                    out_adj[v].add(u)
    return out_adj

rng = random.Random(42)
min_val = 1.0
min_graph = None
fails = 0
for t in range(1500):
    n = rng.randint(4, 11)
    out_adj = random_alpha2(n, rng, digon_p=rng.choice([0.0, 0.05, 0.2]), nonedge_p=rng.uniform(0.1, 0.6))
    qks = get_qks_alpha2(n, out_adj)
    val = min_cov_mwu(n, out_adj, qks, iters=400)
    if val < min_val:
        min_val = val
        min_graph = (n, [sorted(s) for s in out_adj], val)
    if val < 0.48:
        fails += 1
        print(f"LOW! n={n}, val={val:.6f}, out_adj={[sorted(s) for s in out_adj]}")
        if fails >= 5:
            break
print(f"Tested 1500 alpha<=2 digraphs (incl. with sources!): fails={fails}, min_val={min_val:.6f}")
if min_graph:
    print("Tightest:", min_graph)
