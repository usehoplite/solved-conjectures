def analyze(name, n, cols, arcs):
    adj = [0]*n
    out = [0]*n
    for u, v in arcs:
        out[u] |= (1<<v)
        adj[u] |= (1<<v)
        adj[v] |= (1<<u)
    def can_color(k):
        c = [-1]*n
        order = sorted(range(n), key=lambda u: -bin(adj[u]).count('1'))
        def rec(idx):
            if idx == n: return True
            u = order[idx]
            used = 0
            for v in range(n):
                if ((adj[u]>>v)&1) and c[v] != -1:
                    used |= (1<<c[v])
            for col in range(k):
                if not ((used>>col)&1):
                    c[u] = col
                    if rec(idx+1): return True
                    c[u] = -1
            return False
        return rec(0)
    chi = next(k for k in range(1, n+1) if can_color(k))
    all_mask = (1<<n)-1
    def N1(S):
        r = S
        for u in range(n):
            if (S>>u)&1: r |= out[u]
        return r
    def is_bip(M):
        vs = [u for u in range(n) if (M>>u)&1]
        col = {}
        for s in vs:
            if s in col: continue
            col[s] = 0
            q = [s]
            while q:
                u = q.pop()
                for v in vs:
                    if (adj[u]>>v)&1:
                        if v not in col:
                            col[v] = 1 - col[u]
                            q.append(v)
                        elif col[v] == col[u]:
                            return False
        return True
    def has_c3(M):
        vs = [u for u in range(n) if (M>>u)&1]
        for a in vs:
            for b in vs:
                if (out[a]>>b)&1:
                    for c in vs:
                        if (out[b]>>c)&1 and (out[c]>>a)&1:
                            return True
        return False
    max_qks = []
    def bk(R, P, X):
        if P == 0 and X == 0:
            if N1(N1(R)) == all_mask:
                max_qks.append(R)
            return
        PX = P | X
        u = (PX & -PX).bit_length() - 1
        cand = P & (adj[u] | (1<<u))
        while cand:
            v = (cand & -cand).bit_length() - 1
            bit = 1<<v
            na = all_mask & ~adj[v] & ~bit
            bk(R | bit, P & na, X & na)
            P &= ~bit
            X |= bit
            cand &= ~bit
    bk(0, all_mask, 0)
    bip_cnt = sum(1 for S in max_qks if is_bip(all_mask & ~N1(S)))
    c3free_cnt = sum(1 for S in max_qks if not has_c3(all_mask & ~N1(S)))
    print(f"{name}: n={n}, |A|={len(arcs)}, exact chi={chi}, max_qks={len(max_qks)}, bip={bip_cnt}, c3free={c3free_cnt}")
    for i, S in enumerate(max_qks[:8]):
        R = all_mask & ~N1(S)
        vs = [u for u in range(n) if (R>>u)&1]
        sv = [u for u in range(n) if (S>>u)&1]
        print(f"  QK {i}: S={sv} (cols {[cols[u] for u in sv]}), R={vs} (|R|={len(vs)}, bip={is_bip(R)}, c3={has_c3(R)})")

if __name__ == "__main__":
    analyze("G14", 14, [0,1,2,3,4,5,0,1,2,3,4,5,0,1],
    [(0,2),(0,4),(0,7),(0,9),(0,10),(1,0),(1,3),(1,4),(1,5),(1,6),(1,8),(1,10),(1,11),(2,1),(2,3),(2,4),(2,5),(2,10),(3,0),(3,8),(3,11),(3,12),(4,3),(4,5),(4,7),(4,9),(4,12),(4,13),(5,0),(5,3),(5,7),(5,9),(5,10),(6,2),(6,4),(6,5),(6,7),(6,13),(7,3),(7,8),(8,0),(8,4),(8,11),(8,12),(9,1),(9,2),(9,6),(9,10),(9,11),(9,12),(9,13),(10,3),(10,6),(10,7),(11,2),(11,7),(11,10),(11,12),(11,13),(12,1),(12,2),(12,5),(12,7),(12,13),(13,0),(13,3),(13,5),(13,8)])

    analyze("G15", 15, [0,1,2,3,4,5,0,1,2,3,4,5,0,1,2],
    [(0,4),(0,5),(0,8),(0,9),(0,14),(1,0),(1,2),(1,3),(1,4),(1,5),(2,3),(2,6),(2,13),(3,0),(3,6),(3,10),(3,12),(3,14),(4,5),(4,11),(4,13),(4,14),(5,2),(5,7),(5,8),(5,10),(5,12),(5,14),(6,1),(6,4),(6,5),(6,8),(6,9),(6,10),(6,11),(6,13),(6,14),(7,0),(7,2),(7,3),(7,4),(7,6),(7,8),(7,10),(7,12),(8,1),(8,3),(8,4),(8,11),(9,1),(9,4),(9,5),(9,7),(9,8),(9,10),(10,0),(10,1),(10,2),(10,8),(10,11),(10,12),(11,0),(11,2),(11,3),(11,7),(11,9),(11,12),(11,13),(12,1),(12,8),(12,9),(12,13),(13,3),(13,8),(13,10),(14,1),(14,7),(14,9),(14,11),(14,13)])
