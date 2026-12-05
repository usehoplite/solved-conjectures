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

def test_4cycle():
    # 4-cycle p -> y -> k -> q -> p in T0!
    # Plus w -> p (w in T0, enters U at step 1 and stays in U forever)
    # Plus p -> k2 (k2 in U0, leaves U at step 0, tries to return at step 3!)
    verts = ['p', 'y', 'k', 'q', 'w', 'k2', 'u_q', 'u_w', 'u_k', 'r', 'p_init', 'w_keep', 'k_keep']
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    adj = {i: set() for i in range(n)}
    def add(a, b): adj[idx[a]].add(idx[b])
    add('r', 'p_init'); add('p_init', 'r')
    add('r', 'w_keep'); add('p_init', 'w_keep'); add('w_keep', 'w')
    add('r', 'k_keep'); add('p_init', 'k_keep'); add('k_keep', 'k')
    # 4-cycle in T0
    add('p', 'y'); add('y', 'k'); add('k', 'q'); add('q', 'p')
    # w -> p, k -> w (so w not in K2^(0), enters K2^(1))
    add('w', 'p'); add('k', 'w')
    # p -> k2
    add('p', 'k2')
    # keep q, w out of X^(0): p -> u_q -> q, p -> u_w -> w? No, u_q leaves at step 0, enters T^(1) -> blocks q!
    # Wait: u_q2 -> u_q -> q so u_q not in K2^(1)!
    verts += ['u_q2', 'u_w2', 'u_k2']
    for v in ['u_q2', 'u_w2', 'u_k2']:
        idx[v] = len(adj); adj[idx[v]] = set()
    n = len(verts)
    add('p', 'u_q2'); add('p', 'u_q'); add('u_q2', 'u_q'); add('u_q', 'q')
    add('p', 'u_w2'); add('p', 'u_w'); add('u_w2', 'u_w'); add('u_w', 'w')
    # keep k out of X^(0), X^(1): q -> u_k2 -> u_k -> k (leaves at step 1!)
    add('q', 'u_k2'); add('q', 'u_k'); add('u_k2', 'u_k'); add('u_k', 'k')
    # keep y out of X always: r -> y
    add('r', 'y')
    U = {idx[v] for v in ['k2', 'u_q', 'u_q2', 'u_w', 'u_w2', 'u_k', 'u_k2', 'r']}
    T = set(range(n)) - U
    for v in range(n):
        assert any(v in adj[w] for w in range(n)), f"source {verts[v]}"
    for u in U:
        assert any(u in adj[t] for t in T), f"u {verts[u]} not in N+(T)"
    left_U = set()
    for step in range(6):
        X = {t for t in T if not any(t in adj[u] for u in U)}
        K2 = find_out_kernel(n, adj, T)
        srcX = {x for x in X if not any(x in adj[y] for y in X)}
        P = K2 & srcX
        print(f"step {step}: X={[verts[x] for x in sorted(X)]}, K2={[verts[x] for x in sorted(K2)]}, P={[verts[x] for x in sorted(P)]}")
        if P & left_U:
            print("  >>> U -> T -> U HIT:", [verts[x] for x in (P & left_U)])
            break
        if not P:
            break
        U |= P; T -= P
        S = {u for u in U if not any(u in adj[t] for t in T)}
        print(f"        S={[verts[x] for x in sorted(S)]}")
        left_U |= S
        U -= S; T |= S

test_4cycle()
