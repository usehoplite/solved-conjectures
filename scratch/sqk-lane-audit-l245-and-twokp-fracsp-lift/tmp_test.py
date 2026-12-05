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

def test_wq():
    # Step 0: p in P^(0); k2, u2, u1, uw2, uw1 in S^(0)
    # Step 1: q, w in P^(1); p, uq2, uq1 in S^(1)
    # Step 2: qp in P^(2); q in S^(2) (while w stays in U!)
    # Step 3: k2 in K2^(3) cap src(X^(3))!
    verts = ['p', 'k', 'q', 'w', 'qp', 'k2', 'u2', 'u1', 'uw2', 'uw1', 'uq2', 'uq1', 'r', 'p_init', 'w_keep', 'qp_keep']
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    adj = {i: set() for i in range(n)}
    def add(a, b): adj[idx[a]].add(idx[b])
    # Base cycle r <-> p_init
    add('r', 'p_init'); add('p_init', 'r')
    # w_keep in T0 keeps w in U forever, r -> w_keep so w_keep not in X
    add('r', 'w_keep'); add('p_init', 'w_keep'); add('w_keep', 'w')
    # qp_keep in T0 keeps qp in U, r -> qp_keep
    add('r', 'qp_keep'); add('p_init', 'qp_keep'); add('qp_keep', 'qp')
    # p -> k2 -> k -> q -> p, k -> w -> p
    add('p', 'k2'); add('k2', 'k'); add('k', 'q'); add('k', 'w')
    add('q', 'p'); add('w', 'p')
    # r -> k so k not in X ever
    add('r', 'k')
    # u2 -> u1 -> q, p -> u2, p -> u1 (keeps q out of X^(0), both leave at step 0, u2 in K2^(1))
    add('p', 'u2'); add('p', 'u1'); add('u2', 'u1'); add('u1', 'q')
    # uw2 -> uw1 -> w, p -> uw2, p -> uw1
    add('p', 'uw2'); add('p', 'uw1'); add('uw2', 'uw1'); add('uw1', 'w')
    # qp -> q; uq2 -> uq1 -> qp, q -> uq2, q -> uq1 (keeps qp out of X^(0), X^(1); leaves at step 1)
    add('qp', 'q')
    add('q', 'uq2'); add('q', 'uq1'); add('uq2', 'uq1'); add('uq1', 'qp')
    # Make sure qp not in K2^(0): k -> qp? No, if k -> qp then k2 -> k allows qp in K2^(1)!
    # Wait: qp has uq1 in U0, U1, so qp not in X^(0), X^(1), so qp doesn't move at step 0 or 1 anyway!
    # Need qp not in K2^(1) so q can be in K2^(1): wait if qp -> q and qp in K2^(1), q is blocked!
    # So add w_keep -> qp? No, if w_keep -> qp, w_keep not in K2^(1) if p_init -> w_keep!
    # Actually: p_init in K2 always; add k -> qp so qp not in K2^(0), and at step 1 k is not in K2^(1),
    # wait if qp in K2^(1) then qp -> q blocks q! So we need something in K2^(1) to dominate qp, and NOT in K2^(2)!
    # That's p! Wait: p in U^(1)! No, we need a vertex in T^(1) that dominates qp at step 1 and leaves K2 at step 2.
    # Add 'd' in T0 with d -> qp, r -> d, and uq_d in U0 with q -> uq_d -> d?
    # Let's just check if K2^(1) can contain q without d if qp is dominated by uq1? uq1 is in U^(1), not T^(1)!
    # Add p_init -> qp? Then qp never in K2!
    # Add k_qp in T0 with k_qp -> qp, r -> k_qp, and uq_k in U0 with q -> uq_k -> k_qp!
    verts += ['k_qp', 'uq_k']
    for v in ['k_qp', 'uq_k']:
        idx[v] = len(adj)
        adj[idx[v]] = set()
    n = len(verts)
    add('r', 'k_qp'); add('k_qp', 'qp')
    add('q', 'uq_k'); add('uq_k', 'k_qp')
    U = {idx[v] for v in ['k2', 'u2', 'u1', 'uw2', 'uw1', 'uq2', 'uq1', 'uq_k', 'r']}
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
        print(f"step {step}: X={[verts[x] for x in sorted(X)]}, P={[verts[x] for x in sorted(P)]}")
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

test_wq()
