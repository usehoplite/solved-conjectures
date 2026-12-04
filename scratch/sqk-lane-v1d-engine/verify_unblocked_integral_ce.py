def check_d_unb(r, s):
    # 0=t, 1=a, 2,3,4=b1,b2,b3 (C3), 5=z, 6..6+r-1=A, 6+r..6+r+3s-1=B
    n = 6 + r + 3 * s
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    add(0, 1); add(0, 5)
    for b in [2, 3, 4]:
        add(1, b); add(b, 0); add(b, 5)
    add(2, 3); add(3, 4); add(4, 2)
    add(5, 1); add(5, 2) # digon 2 <-> 5 so z -> 2 -> 0 makes z a local-in-king!
    for j in range(r):
        v = 6 + j
        add(1, v)
        add(v, 5)
    for i, b in enumerate([2, 3, 4]):
        for j in range(s):
            v = 6 + r + i * s + j
            add(b, v)
            add(v, 1)

    in_m = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                in_m[v] |= (1 << u)
    sf = all(in_m[u] != 0 for u in range(n))
    # Check unblocked!
    unb = True
    for u in range(n):
        d1 = out[u]
        d2 = 0
        for v in range(n):
            if (d1 >> v) & 1: d2 |= out[v]
        if in_m[u] & ~((1 << u) | d1 | d2):
            print(f"Vertex {u} NOT local-in-king! missing={in_m[u] & ~((1<<u)|d1|d2)}")
            unb = False

    # Check strongly connected
    def bfs(adj_list, start):
        vis = {start}; q = [start]
        while q:
            u = q.pop()
            for v in range(n):
                if ((adj_list[u] >> v) & 1) and v not in vis:
                    vis.add(v); q.append(v)
        return len(vis) == n
    sc = bfs(out, 0) and bfs(in_m, 0)

    # Exact V1D-QK min size at t=0:
    # Core = {0,1,2,3,4,5}. Notice:
    # - A_j only has out-arc to 5 (z) -> 2-dominates {5, 1, 2}, NEVER any other leaf!
    # - B_{i,j} only has out-arc to 1 (a) -> 2-dominates {1, 2, 3, 4} and A!!
    #   WAIT A SECOND!! B_{i,j} -> 1 -> A_k!!
    #   HOLD ON!! Check if B_{i,j} 2-dominates A_k!! YES!!
    #   Let's see what happens when 0 in Q (misses B, so B in Q -> covers A anyway!)
    #   vs when 2 in Q (misses A and B_3, so B_3 in Q -> B_3 -> 1 -> A COVERS ALL OF A!!)
    core_in_t = (1 << 0) | (1 << 2) | (1 << 3) | (1 << 4)
    min_sz = n + 1
    best_q = None
    # Note: since B_{i,j} -> 1 -> A, if Q contains ANY vertex of B, it covers ALL of A!
    # Let's check exact min V1D-QK by branching over core + whether we pick 1 leaf from B_3!
    # Actually let's use exact branch-and-bound on core + group representatives!
    for mask in range(1, 64):
        if not (mask & core_in_t): continue
        if any(((mask >> u) & 1) and (out[u] & mask) for u in range(6)): continue
        # Check which leaves are NOT 2-dominated by mask:
        d1 = 0
        for u in range(6):
            if (mask >> u) & 1: d1 |= out[u]
        d2 = 0
        for u in range(n):
            if (d1 >> u) & 1: d2 |= out[u]
        r2 = mask | d1 | d2
        # Leaves in B not in r2: NONE of them can be 2-dominated by A or by other B!
        # (Check: A -> 5 -> {1,2}, so A -> 5 -> 2 -> B_1 is dist 3! B -> 1 -> {2,3,4} -> B is dist 3!)
        # Wait: B_{i,j} -> 1 -> A DOES 2-dominate A!
        # So:
        # 1) All uncovered B leaves MUST be in Q!
        unc_B = 0
        for idx in range(6 + r, n):
            if not ((r2 >> idx) & 1):
                unc_B |= (1 << idx)
        # Check if unc_B conflicts with mask (B -> 1, b_i -> B):
        # If 1 in mask, then 1->b_i->B so unc_B=0 anyway!
        full_q = mask | unc_B
        # Recompute r2 with unc_B added!
        fd1 = 0
        for u in range(n):
            if (full_q >> u) & 1: fd1 |= out[u]
        fd2 = 0
        for u in range(n):
            if (fd1 >> u) & 1: fd2 |= out[u]
        fr2 = full_q | fd1 | fd2
        # Now any STILL uncovered A leaves MUST be in Q!
        unc_A = 0
        for idx in range(6, 6 + r):
            if not ((fr2 >> idx) & 1):
                unc_A |= (1 << idx)
        full_q |= unc_A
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
            best_q = full_q
    print(f"D_unb(r={r}, s={s}): n={n}, sf={sf}, sc={sc}, unb={unb}, floor(n/2)={n//2}, min_v1d={min_sz} (CE={min_sz > n//2})")

check_d_unb(10, 5)
