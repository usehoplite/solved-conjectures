#!/usr/bin/env python3
def test_hd3_allmin_ce(m=4):
    # Vertices:
    # 0: v (parent of L_0)
    # 1: q_1
    # 2: x
    # 3: w
    # 4: q_0
    # 5: y
    # 6: z
    n = 7 + m + (m + 1) + m + m
    arcs = [
        (0, 1), (1, 2), (2, 0), # Core 1: 0 -> q1 -> x -> 0
        (1, 3),                 # q1 -> w
        (3, 4),                 # w -> q0
        (4, 5), (5, 6), (6, 4), # Core 2: q0 -> y -> z -> q0
    ]
    cur = 7
    L0 = list(range(cur, cur + m)); cur += m
    U  = list(range(cur, cur + m + 1)); cur += m + 1
    Lq0 = list(range(cur, cur + m)); cur += m
    Ly = list(range(cur, cur + m)); cur += m
    for u in L0: arcs.append((0, u))
    for u in U:  arcs.append((3, u))
    for u in Lq0: arcs.append((4, u))
    for u in Ly:  arcs.append((5, u))

    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        out[u] |= 1 << v
        inn[v] |= 1 << u
    assert all(inn[i] != 0 for i in range(n)), "Not source-free!"
    assert all((out[i] & inn[i]) == 0 for i in range(n)), "Not oriented!"

    r2 = [0] * n
    adj = [0] * n
    for i in range(n):
        r = (1 << i) | out[i]
        o = out[i]
        while o:
            j = (o & -o).bit_length() - 1; o &= o - 1
            r |= out[j]
        r2[i] = r
        adj[i] = (1 << i) | out[i] | inn[i]
    all_m = (1 << n) - 1
    qks = []
    def dfs(v, cur_m, cov, avail):
        if cov == all_m:
            qks.append(cur_m)
        if v >= n: return
        rem = avail & (~((1 << v) - 1))
        if cov != all_m:
            mc = cov; t = rem
            while t:
                u = (t & -t).bit_length() - 1; t &= t - 1
                mc |= r2[u]
            if mc != all_m: return
        if not rem: return
        u = (rem & -rem).bit_length() - 1
        dfs(u + 1, cur_m | (1 << u), cov | r2[u], avail & ~adj[u])
        dfs(u + 1, cur_m, cov, avail & ~(1 << u))
    dfs(0, 0, 0, all_m)

    undir = [out[i] | inn[i] for i in range(n)]
    d3 = [0] * n
    for i in range(n):
        s1 = undir[i]
        s2 = s1; t = s1
        while t: j = (t & -t).bit_length() - 1; t &= t - 1; s2 |= undir[j]
        s3 = s2; t = s2
        while t: j = (t & -t).bit_length() - 1; t &= t - 1; s3 |= undir[j]
        d3[i] = s3 & ~(1 << i)

    def max_matching(q_mask, nb):
        mr = [-1] * n
        vmq = all_m & ~q_mask
        def aug(u, vis):
            cand = nb[u] & vmq & ~vis[0]
            while cand:
                v = (cand & -cand).bit_length() - 1; cand &= cand - 1
                vis[0] |= 1 << v
                if mr[v] == -1 or aug(mr[v], vis):
                    mr[v] = u; return True
            return False
        cnt = 0; qm = q_mask
        while qm:
            u = (qm & -qm).bit_length() - 1; qm &= qm - 1
            if aug(u, [0]): cnt += 1
        return cnt

    min_sz = min(bin(q).count("1") for q in qks)
    min_qks = [q for q in qks if bin(q).count("1") == min_sz]
    hd3_min_defs = [min_sz - max_matching(q, d3) for q in min_qks]
    hd3_all_defs = [bin(q).count("1") - max_matching(q, d3) for q in qks]
    print(f"m={m}, n={n}, #qks={len(qks)}, min_qk={min_sz}, #min_qks={len(min_qks)}")
    print(f"  Hd3 defs on min QKs: {hd3_min_defs}")
    print(f"  Hd3_any best def: {min(hd3_all_defs)} (#ok={hd3_all_defs.count(0)})")
    for q in min_qks:
        verts = [i for i in range(n) if (q >> i) & 1]
        print(f"  min QK: {verts}, Hd3 def = {min_sz - max_matching(q, d3)}")

test_hd3_allmin_ce(4)
