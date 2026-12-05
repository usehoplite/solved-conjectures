import random

def max_indep_size(n, adj):
    und = [0] * n
    for u in range(n):
        for v in adj[u]:
            und[u] |= (1 << v); und[v] |= (1 << u)
    best = 0
    def dfs(start, sz, forb):
        nonlocal best
        if sz > best: best = sz
        for u in range(start, n):
            if not ((forb >> u) & 1):
                dfs(u + 1, sz + 1, forb | (1 << u) | und[u])
    dfs(0, 0, 0)
    return best

random.seed(999)
tested = 0
fails = 0
for trial in range(3000):
    n = random.randint(4, 10)
    adj = [set() for _ in range(n)]
    if trial % 2 == 0:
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
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]: radj[v].add(u)
    if any(len(radj[u]) == 0 for u in range(n)):
        continue
    if max_indep_size(n, adj) > 2:
        continue
    tested += 1
    w = [random.choice([0, 1, 2, 5, 20, 100]) for _ in range(n)]
    if sum(w) == 0: w[0] = 1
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
        fails += 1
        if fails <= 2:
            print("SF NON-QK MAX:", n, w, adj, "best_S:", best_S, "N1:", N1(best_S))
print(f"Tested {tested} SF alpha<=2 graphs: non-QK maximizers = {fails}")
