def kings_and_U(n, adj):
    U = []
    K = []
    full = (1 << n) - 1
    for u in range(n):
        reach = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            reach |= adj[v]
            m ^= lsb
        uncov = full ^ reach
        U.append(uncov)
        if uncov == 0:
            K.append(u)
    return K, U

def is_source_free(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def is_sc(n, adj):
    for s in range(n):
        vis = 1 << s
        q = 1 << s
        while q:
            lsb = q & -q
            u = lsb.bit_length() - 1
            q ^= lsb
            nxt = adj[u] & ~vis
            vis |= nxt
            q |= nxt
        if vis != (1 << n) - 1:
            return False
    return True

def max_indep_size_le_2(n, adj):
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    for a in range(n):
        for b in range(a + 1, n):
            if (undir[a] >> b) & 1:
                continue
            for c in range(b + 1, n):
                if not ((undir[a] >> c) & 1) and not ((undir[b] >> c) & 1):
                    return False
    return True

def all_qks(n, adj):
    full = (1 << n) - 1
    reach2 = []
    for u in range(n):
        r = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            r |= adj[v]
            m ^= lsb
        reach2.append(r)
    qks = []
    for u in range(n):
        if reach2[u] == full:
            qks.append((u,))
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if (reach2[u] | reach2[v]) == full:
                qks.append((u, v))
    return qks

def check_graph(name, n, edges, S, vstar):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= (1 << v)
    K, U = kings_and_U(n, adj)
    B = [v for v in range(n) if v not in K]
    qks = all_qks(n, adj)
    b_semi = all(((adj[u] >> v) & 1) or ((adj[v] >> u) & 1) for u in B for v in B if u != v)
    vstar_avoid_cov_S = [Q for Q in qks if vstar not in Q and all(any(q == b or ((adj[q] >> b) & 1) for q in Q) for b in S)]
    print(f"=== {name} (n={n}) ===")
    print("  SC:", is_sc(n, adj), "SF:", is_source_free(n, adj), "alpha<=2:", max_indep_size_le_2(n, adj))
    print("  K:", K, "B:", B, "B semicomplete:", b_semi)
    print("  U:", [(i, [j for j in range(n) if (U[i] >> j) & 1]) for i in range(n)])
    print("  v* non-adj to S:", all(not ((adj[vstar] >> b) & 1) and not ((adj[b] >> vstar) & 1) for b in S))
    print("  U(b) == {v*} for all b in S:", all(U[b] == (1 << vstar) for b in S))
    print("  All QKs:", qks)
    print("  v*-avoiding QKs 1-covering S:", vstar_avoid_cov_S)

edges1 = [
    (0, 1), (1, 2), (2, 0),
    (3, 0), (3, 1), (3, 2), (3, 6),
    (4, 3), (4, 0), (4, 1), (4, 2),
    (5, 4), (5, 3),
    (6, 5), (6, 3),
]
check_graph("CatchB_7v_arbUb", 7, edges1, {0, 1, 2}, 6)

edges2 = edges1 + [
    (0, 7), (1, 7), (2, 7),
    (7, 3), (7, 4), (7, 5),
    (6, 7), (5, 7),
]
check_graph("CatchB_8v_exactUb", 8, edges2, {0, 1, 2}, 6)
