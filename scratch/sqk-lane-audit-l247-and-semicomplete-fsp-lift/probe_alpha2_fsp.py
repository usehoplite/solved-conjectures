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

def min_cov_lp(n, out_adj, qks):
    # Use scipy if available, else multiplicative weights
    try:
        from scipy.optimize import linprog
        import numpy as np
        m = len(qks)
        # Maximize t s.t. sum_j A[i,j] p_j >= t, sum p_j = 1, p_j >= 0
        # Variables: p_0..p_{m-1}, t
        c = np.zeros(m + 1)
        c[m] = -1.0
        A_ub = np.zeros((n, m + 1))
        for j, q in enumerate(qks):
            n1 = set(q)
            for u in q:
                n1 |= out_adj[u]
            for i in n1:
                A_ub[i, j] = -1.0
            A_ub[:, m] = 1.0
        b_ub = np.zeros(n)
        A_eq = np.zeros((1, m + 1))
        A_eq[0, :m] = 1.0
        b_eq = np.array([1.0])
        bounds = [(0, None)] * m + [(0, 1)]
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
        return -res.fun
    except Exception:
        return None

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
fails = 0
for t in range(3000):
    n = rng.randint(4, 12)
    out_adj = random_alpha2(n, rng, digon_p=rng.choice([0.0, 0.05, 0.2]), nonedge_p=rng.uniform(0.1, 0.6))
    qks = get_qks_alpha2(n, out_adj)
    val = min_cov_lp(n, out_adj, qks)
    if val is None:
        print("scipy not available")
        break
    if val < min_val:
        min_val = val
    if val < 0.5 - 1e-9:
        fails += 1
        print(f"FAIL! n={n}, val={val:.6f}, out_adj={out_adj}")
        break
print(f"Tested 3000 alpha<=2 digraphs (incl. with sources!): fails={fails}, min_val={min_val:.6f}")
