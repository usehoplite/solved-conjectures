def check_cayley(a, b, S):
    n = a * b
    def id_(x, y): return (x % a) * b + (y % b)
    out = [0]*n; inn = [0]*n
    for x in range(a):
        for y in range(b):
            u = id_(x, y)
            for dx, dy in S:
                v = id_(x + dx, y + dy)
                if u != v:
                    out[u] |= (1 << v); inn[v] |= (1 << u)
    out2 = [0]*n
    for v in range(n):
        c = (1 << v) | out[v]
        for u in range(n):
            if (out[v] >> u) & 1: c |= out[u]
        out2[v] = c
    all_m = (1 << n) - 1
    sub = all_m & ~(1 | out[0] | inn[0])
    verts = [v for v in range(n) if (sub >> v) & 1]
    k = len(verts)
    adj = [0]*k; sub_out2 = [0]*k
    for i, u in enumerate(verts):
        o = out[u] & sub
        o2 = (1 << u) | o
        for w in verts:
            if (o >> w) & 1: o2 |= (out[w] & sub)
        sub_out2[i] = o2
        nb = (out[u] | inn[u]) & sub
        for j, v in enumerate(verts):
            if (nb >> v) & 1: adj[i] |= (1 << j)
    suf = [0]*(k+1)
    for i in range(k-1, -1, -1): suf[i] = suf[i+1] | sub_out2[i]
    qks = []; good = []
    def dfs(idx, cur, cov, forb):
        if (cov | suf[idx]) != sub: return
        if idx == k:
            if cov == sub:
                qks.append(cur)
                fc = out2[0]
                for v in verts:
                    if (cur >> v) & 1: fc |= out2[v]
                if fc == all_m: good.append(cur)
            return
        if not ((forb >> idx) & 1):
            dfs(idx+1, cur | (1 << verts[idx]), cov | sub_out2[idx], forb | adj[idx])
        dfs(idx+1, cur, cov, forb)
    dfs(0, 0, 0, 0)
    print(f"Z{a}xZ{b} S={S}: |M(0)|={k}, |Q(M(0))|={len(qks)}, |good|={len(good)}")

check_cayley(3, 7, [(1,0), (0,1), (1,1), (2,1), (0,2)])
check_cayley(3, 7, [(1,0), (0,1), (1,1), (2,1), (0,2), (1,2)])
check_cayley(3, 7, [(1,0), (0,1), (1,1), (2,1), (0,2), (0,3)])
check_cayley(3, 8, [(1,0), (0,1), (1,1), (2,1), (0,2)])
check_cayley(3, 6, [(1,0), (0,1), (1,1), (2,1), (0,2)])
check_cayley(3, 7, [(1,0), (0,1), (1,1), (2,1), (0,3)])
check_cayley(3, 7, [(1,0), (0,1), (1,1), (2,1), (0,2), (1,3), (2,3)])
check_cayley(3, 7, [(1,0), (0,1), (1,1), (2,1), (0,2), (0,3), (1,3), (2,3)])
