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

random.seed(42)
for trial in range(5000):
    n = random.randint(4, 6)
    adj = [set() for _ in range(n)]
    k = random.randint(1, n - 1)
    for grp in [range(0, k), range(k, n)]:
        for u in grp:
            for v in grp:
                if u < v:
                    if random.random() < 0.5: adj[u].add(v)
                    else: adj[v].add(u)
    for u in range(k):
        for v in range(k, n):
            if random.random() < 0.25: adj[u].add(v)
            if random.random() < 0.25: adj[v].add(u)
    if max_indep_size(n, adj) > 2:
        continue
    w = [random.randint(1, 5) for _ in range(n)]
    W = sum(w)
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
        print(f"Found n={n}, w={w}, W={W}")
        print("adj:", adj)
        print("best_S (not QK):", best_S, "N1:", N1(best_S), "w(N1):", sum(w[x] for x in N1(best_S)))
        qks = [S for S in indep if is_qk(S)]
        for q in sorted(qks, key=lambda S: -sum(w[x] for x in N1(S)))[:5]:
            print("  QK:", q, "N1:", N1(q), "w(N1):", sum(w[x] for x in N1(q)))
        break
