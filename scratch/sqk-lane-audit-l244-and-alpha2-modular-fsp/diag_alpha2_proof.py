import random
from fractions import Fraction

def max_indep_size(n, adj):
    und = [0] * n
    for u in range(n):
        for v in adj[u]:
            und[u] |= (1 << v)
            und[v] |= (1 << u)
    best = 0
    def dfs(start, sz, forb):
        nonlocal best
        if sz > best: best = sz
        for u in range(start, n):
            if not ((forb >> u) & 1):
                dfs(u + 1, sz + 1, forb | (1 << u) | und[u])
    dfs(0, 0, 0)
    return best

def gen_alpha2(n, mode):
    adj = [set() for _ in range(n)]
    if mode == 0:
        k = random.randint(1, n - 1)
        for grp in [range(0, k), range(k, n)]:
            for u in grp:
                for v in grp:
                    if u < v:
                        r = random.random()
                        if r < 0.45: adj[u].add(v)
                        elif r < 0.9: adj[v].add(u)
                        else: adj[u].add(v); adj[v].add(u)
        p = random.uniform(0.0, 0.35)
        for u in range(k):
            for v in range(k, n):
                if random.random() < p: adj[u].add(v)
                if random.random() < p: adj[v].add(u)
    else:
        parts = [i % 5 for i in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if (parts[v] - parts[u]) % 5 in (0, 2, 3):
                    r = random.random()
                    if r < 0.45: adj[u].add(v)
                    elif r < 0.9: adj[v].add(u)
                    else: adj[u].add(v); adj[v].add(u)
                else:
                    if random.random() < 0.15: adj[u].add(v)
                    if random.random() < 0.15: adj[v].add(u)
    return adj

random.seed(42)
non_qk_max = 0
half_cov_fails = 0
fsp_star_fails = 0
tested = 0

for trial in range(1000):
    n = random.randint(4, 10)
    adj = gen_alpha2(n, trial % 2)
    if max_indep_size(n, adj) > 2:
        continue
    tested += 1
    # Random weights (including zeros!)
    w = [random.choice([0, 0, 1, 2, 5, 10]) for _ in range(n)]
    if sum(w) == 0:
        w[0] = 1
    W = sum(w)
    # All indep sets of size 1 or 2
    indep = [{u} for u in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u] and u not in adj[v]:
                indep.append({u, v})
    def N1(S):
        r = set(S)
        for u in S: r |= adj[u]
        return r
    def is_qk(S):
        r1 = N1(S)
        r2 = set(r1)
        for u in r1: r2 |= adj[u]
        return len(r2) == n
    best_S = max(indep, key=lambda S: (sum(w[x] for x in N1(S)), len(N1(S))))
    if not is_qk(best_S):
        non_qk_max += 1
    qks = [S for S in indep if is_qk(S)]
    best_qk = max(qks, key=lambda S: sum(w[x] for x in N1(S)))
    if 2 * sum(w[x] for x in N1(best_qk)) < W:
        half_cov_fails += 1
        print("HALF_COV FAIL!", n, w, adj)
    # Also test FSP*: 2*w(N^+(Q)) + w(Q) >= W
    best_star = max(qks, key=lambda S: 2 * sum(w[x] for x in (N1(S) - S)) + sum(w[x] for x in S))
    if 2 * sum(w[x] for x in (N1(best_star) - best_star)) + sum(w[x] for x in best_star) < W:
        fsp_star_fails += 1

print(f"Tested {tested}: non_qk_max={non_qk_max}, half_cov_fails={half_cov_fails}, fsp_star_fails={fsp_star_fails}")
