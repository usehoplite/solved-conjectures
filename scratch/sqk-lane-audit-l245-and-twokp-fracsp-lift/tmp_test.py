import random

def find_out_kernel(n, adj, subset):
    def solve(uncov, elig, K):
        if not uncov:
            return K
        best_cands = None
        for u in uncov:
            cands = [w for w in elig if w == u or u in adj[w]]
            if not cands:
                return None
            if best_cands is None or len(cands) < len(best_cands):
                best_cands = cands
        for w in best_cands:
            new_uncov = uncov - {w} - adj[w]
            new_elig = {x for x in elig if x != w and x not in adj[w] and w not in adj[x]}
            res = solve(new_uncov, new_elig, K | {w})
            if res is not None:
                return res
        return None
    return solve(set(subset), set(subset), set())

def stress():
    rng = random.Random(123)
    u_to_t_to_u = 0
    t_to_u_to_t = 0
    max_steps = 0
    steps_ge3 = 0
    for tr in range(10000):
        n = rng.randint(5, 12)
        k = rng.randint(1, n-1)
        U0 = set(range(k))
        T0 = set(range(k, n))
        adj = {v: set() for v in range(n)}
        p = rng.choice([0.15, 0.2, 0.3])
        # symmetric + acyclic or 2-dicolorable
        for u in U0:
            for v in U0:
                if u < v and rng.random() < p:
                    adj[u].add(v)
                    if rng.random() < 0.3:
                        adj[v].add(u)
        for u in T0:
            for v in T0:
                if u < v and rng.random() < p:
                    adj[u].add(v)
        for u in U0:
            for v in T0:
                if rng.random() < p:
                    adj[u].add(v)
                if rng.random() < p:
                    adj[v].add(u)
        for v in range(n):
            if not any(v in adj[w] for w in range(n)):
                other = T0 if v in U0 else U0
                adj[rng.choice(list(other))].add(v)
        U, T = set(U0), set(T0)
        while True:
            cand = [u for u in U if not any(u in adj[t] for t in T)]
            if not cand:
                break
            u = cand[0]
            U.remove(u); T.add(u)
        left_U = set()
        left_T = set()
        for step in range(40):
            X = {t for t in T if not any(t in adj[u] for u in U)}
            K2 = find_out_kernel(n, adj, T)
            if K2 is None:
                break
            srcX = {x for x in X if not any(x in adj[y] for y in X)}
            P_all = K2 & srcX
            if not P_all:
                max_steps = max(max_steps, step)
                if step >= 3:
                    steps_ge3 += 1
                break
            P = {rng.choice(list(P_all))} if rng.random() < 0.7 else P_all
            if P & left_U:
                u_to_t_to_u += 1
                print(f"HIT U->T->U at trial {tr}, step {step}, n={n}, P={P}, left_U={left_U}")
                return
            left_T |= P
            U |= P; T -= P
            S = {u for u in U if not any(u in adj[t] for t in T)}
            if S & left_T:
                t_to_u_to_t += 1
            left_U |= S
            U -= S; T |= S
    print(f"DONE 10000: U->T->U={u_to_t_to_u}, T->U->T={t_to_u_to_t}, max_steps={max_steps}, steps_ge3={steps_ge3}")

stress()
