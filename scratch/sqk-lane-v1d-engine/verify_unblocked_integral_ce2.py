def check_d_unb2(r, s):
    # 0=t, 1=a, 2,3,4=b1,b2,b3 (C3), 5=z (for A), 6=w (for B)
    # 7..7+r-1 = A, 7+r..7+r+3s-1 = B
    n = 7 + r + 3 * s
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    add(0, 1); add(0, 5); add(0, 6)
    for b in [2, 3, 4]:
        add(1, b); add(b, 0); add(b, 5); add(b, 6)
    add(2, 3); add(3, 4); add(4, 2)
    add(5, 1); add(5, 2)
    add(6, 2); add(6, 3); add(6, 4)
    for j in range(r):
        v = 7 + j
        add(1, v); add(v, 5)
    for i, b in enumerate([2, 3, 4]):
        for j in range(s):
            v = 7 + r + i * s + j
            add(b, v); add(v, 6)

    in_m = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                in_m[v] |= (1 << u)
    sf = all(in_m[u] != 0 for u in range(n))
    unb = True
    for u in range(n):
        d1 = out[u]; d2 = 0
        for v in range(n):
            if (d1 >> v) & 1: d2 |= out[v]
        if in_m[u] & ~((1 << u) | d1 | d2):
            print(f"NOT LIK: {u}")
            unb = False

    def bfs(adj_list, start):
        vis = {start}; q = [start]
        while q:
            u = q.pop()
            for v in range(n):
                if ((adj_list[u] >> v) & 1) and v not in vis:
                    vis.add(v); q.append(v)
        return len(vis) == n
    sc = bfs(out, 0) and bfs(in_m, 0)

    # Exact verification of ALL V1D-QKs at t=0:
    # Check that NO leaf 2-dominates ANY other leaf!
    leaf_mask = ((1 << n) - 1) ^ ((1 << 7) - 1)
    for u in range(7, n):
        d1 = out[u]; d2 = 0
        for v in range(n):
            if (d1 >> v) & 1: d2 |= out[v]
        assert ((d1 | d2) & leaf_mask) == 0, f"leaf {u} reaches another leaf!"

    # Also check that EVERY vertex of core_in_t = {0,2,3,4} has arcs to 5 and 6, so 5 and 6 can NEVER be in a V1D-QK!
    core_in_t = (1 << 0) | (1 << 2) | (1 << 3) | (1 << 4)
    min_sz = n + 1
    for mask in range(1, 128):
        if not (mask & core_in_t): continue
        if any(((mask >> u) & 1) and (out[u] & mask) for u in range(7)): continue
        d1 = 0
        for u in range(7):
            if (mask >> u) & 1: d1 |= out[u]
        d2 = 0
        for u in range(n):
            if (d1 >> u) & 1: d2 |= out[u]
        r2 = mask | d1 | d2
        # Since no leaf 2-dominates any other leaf, every leaf NOT in r2 MUST be in Q!
        unc_leaves = leaf_mask & ~r2
        full_q = mask | unc_leaves
        # verify independent and 2-dominating
        if any(((full_q >> u) & 1) and (out[u] & full_q) for u in range(n)): continue
        fd1 = 0
        for u in range(n):
            if (full_q >> u) & 1: fd1 |= out[u]
        fd2 = 0
        for u in range(n):
            if (fd1 >> u) & 1: fd2 |= out[u]
        if (full_q | fd1 | fd2) != (1 << n) - 1: continue
        if full_q.bit_count() < min_sz:
            min_sz = full_q.bit_count()
    print(f"D_unb2(r={r}, s={s}): n={n}, sf={sf}, sc={sc}, unb={unb}, floor(n/2)={n//2}, min_v1d={min_sz} (CE={min_sz > n//2})")

for r, s in [(8, 4), (10, 5), (12, 6), (14, 7)]:
    check_d_unb2(r, s)
