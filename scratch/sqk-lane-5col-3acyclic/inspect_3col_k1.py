def analyze(name, n, arcs):
    col = [i % 3 for i in range(n)]
    out = [0]*n
    inn = [0]*n
    for u, v in arcs:
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    full = (1 << n) - 1
    assert all(inn[v] != 0 for v in range(n))
    def closed_out(S):
        r = S
        for v in range(n):
            if (S >> v) & 1: r |= out[v]
        return r
    def enum_qks():
        res = []
        def dfs(idx, cur, forbid):
            if idx == n:
                n1 = closed_out(cur)
                if closed_out(n1) == full: res.append(cur)
                return
            dfs(idx+1, cur, forbid)
            if not ((forbid >> idx) & 1):
                dfs(idx+1, cur | (1<<idx), forbid | out[idx] | inn[idx] | (1<<idx))
        dfs(0, 0, 0)
        return res
    def enum_ok(mask):
        verts = [v for v in range(n) if (mask >> v) & 1]
        res = []
        def dfs(idx, cur, forbid):
            if idx == len(verts):
                if (closed_out(cur) & mask) == mask: res.append(cur)
                return
            v = verts[idx]
            dfs(idx+1, cur, forbid)
            if not ((forbid >> v) & 1):
                dfs(idx+1, cur | (1<<v), forbid | out[v] | inn[v] | (1<<v))
        dfs(0, 0, 0)
        return res

    qks = enum_qks()
    disj = [(q1, q2) for i, q1 in enumerate(qks) for q2 in qks[i+1:] if (q1 & q2) == 0]
    C = [sum(1 << i for i in range(n) if col[i] == c) for c in range(3)]
    ks = enum_ok(C[0] | C[1])
    bad_ks = [k for k in ks if all((k & q) != 0 for q in qks)]
    print(f"{name}: n={n}, |Q(D)|={len(qks)}, disj_pairs={len(disj)}, |OK(C0 U C1)|={len(ks)}, bad_K1s={len(bad_ks)}")
    for k in bad_ks[:2]:
        vs = [v for v in range(n) if (k >> v) & 1]
        print("  bad K1:", vs, "cols:", [col[v] for v in vs])
        # Check if k is minimal QK
        is_min = not any((q != k and (q & k) == q) for q in qks)
        print("  is minimal QK?", is_min)

analyze("3col-digons-n8", 8, [(2,7),(3,5),(3,7),(4,0),(4,2),(4,6),(5,0),(5,4),(5,7),(6,1),(6,2),(6,5),(7,0),(7,3),(7,6)])
analyze("3col-ori-n10", 10, [(0,8),(1,8),(2,4),(2,7),(3,2),(3,5),(4,0),(4,8),(4,9),(5,4),(6,7),(7,0),(7,3),(7,9),(8,6),(8,7),(9,1),(9,2),(9,5),(9,8)])
