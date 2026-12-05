import random

def all_out_kernels(out_adj, subset):
    sub = list(subset)
    if not sub:
        return [set()]
    sub_set = set(sub)
    ks = []
    def bt(idx, cur, dom):
        if len(dom) == len(sub_set):
            ks.append(set(cur))
            return
        if idx == len(sub):
            return
        v = sub[idx]
        if all(v not in out_adj[u] and u not in out_adj[v] for u in cur):
            bt(idx+1, cur+[v], dom | {v} | (out_adj[v] & sub_set))
        bt(idx+1, cur, dom)
    bt(0, [], set())
    return ks

out_adj = [{3}, {5}, {1, 4, 5}, {2}, {0}, {1}]
n = 6

def check_no_return_dfs(n, out_adj, U0, T0, use_src=True):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            in_adj[v].add(u)
    S_init = {u for u in U0 if not (in_adj[u] & T0)}
    U = U0 - S_init
    T = T0 | S_init
    visited = set()
    def dfs(U, T, M, trace):
        key = (frozenset(U), frozenset(M))
        if key in visited:
            return None
        visited.add(key)
        X = {v for v in T if not (in_adj[v] & U)}
        srcX = {v for v in X if not (in_adj[v] & X)}
        for K2 in all_out_kernels(out_adj, T):
            P = (K2 & srcX) if use_src else (K2 & X)
            if not P:
                continue
            if P & M:
                return trace + [(set(U), set(T), set(X), set(srcX), set(K2), set(P), set(M))]
            U_p = U | P
            T_p = T - P
            S = {u for u in U_p if not (in_adj[u] & T_p)}
            res = dfs(U_p - S, T_p | S, M | S, trace + [(set(U), set(T), set(X), set(srcX), set(K2), set(P), set(S))])
            if res is not None:
                return res
        return None
    return dfs(U, T, set(), [])

for use_src in [False, True]:
    found = None
    for mask in range(1, (1<<n)-1):
        U0 = {i for i in range(n) if (mask>>i)&1}
        T0 = set(range(n)) - U0
        res = check_no_return_dfs(n, out_adj, U0, T0, use_src=use_src)
        if res is not None:
            found = (U0, T0, res)
            break
    print(f"6v use_src={use_src}: found={found is not None}")
    if found:
        U0, T0, res = found
        print(f"  U0={U0}, T0={T0}")
        for i, row in enumerate(res):
            print(f"  step {i}: {row}")

rng = random.Random(999)
viols = 0
for t in range(1000):
    n = rng.randint(5, 8)
    out = [set() for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < 0.28:
                out[u].add(v)
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]: inn[v].add(u)
    for v in range(n):
        if not inn[v]:
            w = rng.choice([x for x in range(n) if x != v])
            out[w].add(v); inn[v].add(w)
    u_sz = rng.randint(1, n-1)
    U0 = set(range(u_sz)); T0 = set(range(u_sz, n))
    res = check_no_return_dfs(n, out, U0, T0, use_src=True)
    if res is not None:
        viols += 1
        print("VIOLATION on random SF:", n, out, U0, T0)
        break
print(f"All-kernel DFS on 1000 arbitrary SF digraphs (use_src=True): viols={viols}")
