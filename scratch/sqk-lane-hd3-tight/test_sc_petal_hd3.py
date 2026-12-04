#!/usr/bin/env python3
"""Verify strongly connected oriented counterexample to Hd3_anymin (and b1f2_anymin)."""

def check_digraph(name, n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert u != v
        out[u] |= 1 << v
        inn[v] |= 1 << u
    sf = all(inn[i] != 0 for i in range(n))
    skf = all(out[i] != 0 for i in range(n))
    ori = all((out[i] & inn[i]) == 0 for i in range(n))
    all_m = (1 << n) - 1
    sc = True
    for adj in (out, inn):
        vis = 1; q = 1
        while q:
            u = (q & -q).bit_length() - 1; q &= q - 1
            nxt = adj[u] & ~vis; vis |= nxt; q |= nxt
        if vis != all_m:
            sc = False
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
    qks = []
    def dfs(v, cur_m, cov, avail):
        rem = avail & (~((1 << v) - 1))
        if not rem:
            if cov == all_m:
                qks.append(cur_m)
            return
        if cov != all_m:
            mc = cov; t = rem
            while t:
                u = (t & -t).bit_length() - 1; t &= t - 1
                mc |= r2[u]
            if mc != all_m: return
        u = (rem & -rem).bit_length() - 1
        dfs(u + 1, cur_m | (1 << u), cov | r2[u], avail & ~adj[u])
        dfs(u + 1, cur_m, cov, avail & ~(1 << u))
    dfs(0, 0, 0, all_m)

    undir = [out[i] | inn[i] for i in range(n)]
    d3 = [0] * n
    d4 = [0] * n
    for i in range(n):
        s1 = undir[i]
        s2 = s1; t = s1
        while t: j = (t & -t).bit_length() - 1; t &= t - 1; s2 |= undir[j]
        s3 = s2; t = s2
        while t: j = (t & -t).bit_length() - 1; t &= t - 1; s3 |= undir[j]
        s4 = s3; t = s3
        while t: j = (t & -t).bit_length() - 1; t &= t - 1; s4 |= undir[j]
        d3[i] = s3 & ~(1 << i)
        d4[i] = s4 & ~(1 << i)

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
    hd3_min = [min_sz - max_matching(q, d3) for q in min_qks]
    hd4_min = [min_sz - max_matching(q, d4) for q in min_qks]
    hd3_any = min(bin(q).count("1") - max_matching(q, d3) for q in qks)
    print(f"{name}: n={n} sf={sf} skf={skf} ori={ori} sc={sc} #qks={len(qks)} min_qk={min_sz} #min={len(min_qks)}")
    print(f"  Hd3_min_defs={hd3_min} (min={min(hd3_min)}) | Hd4_min_defs={hd4_min} | Hd3_any_best={hd3_any}")

def make_SC_Petal_Hd3(m=6, r=7):
    # Core 1: 0 -> 1 -> 2 -> 0 (v=0, q1=1, x=2)
    # Bridge: 1 -> 3 (w=3), 3 -> 4 (q0=4)
    # Petals on q0=4: 4 -> y_i -> z_i -> 4 (i=0..r-1)
    # Leaves L0 (size m): 0 -> L0 -> a (sink-collector C_3: a->b->c->a)
    # Leaves U (size m+1): 3 -> U -> a
    # Return arc to make SC without creating shortcuts to L0 or spoiling QKs:
    # c -> d -> 2 (so dist(L0, U) is 2 via a? WAIT: if L0 -> a and U -> a, then dist(L0, U) = 2!!)
    # AHA!! Don't route L0 and U to the SAME vertex a!
    # Route L0 -> a1 -> b1 -> c1 -> a1, and c1 -> 2 (dist from L0 to 2 is 2 via 0, or 4 via a1-b1-c1-2;
    #   and dist from L0 to U is >= 4 if U routes to q0 or to its own cycle or directly to 4?
    #   Wait: U -> y_0? No, if U -> 4 (q0), then U is blocked by q0! Wait: if u in U has u -> q0,
    #   then when q0 in Q, U CANNOT be in Q — wait, U IS 2-dominated by q1 -> w -> U, so we WANT U NOT
    #   to be in Q when {0, q0} is picked? NO! We WANT U to be FORCED into Q when {0, q0} is picked!
    #   So U must NOT be adjacent to 0 or q0! Route U -> c1? Wait: if L0 -> a1 -> b1 -> c1 -> a1
    #   and U -> d1 -> e1 -> 2 (and e1 -> d1? no, oriented: U -> a2 -> b2 -> c2 -> a2, c2 -> 2, and c1 -> 2)!
    #   Wait: if c1 -> 2, then from L0: L0 - a1 - b1 - c1 (dist 3) - 2 (already at dist 2 from L0!)!
    #   What is N^{<=3}(L0)? {0, 1, 2, 3, a1, b1, c1, c2}! Only 8 vertices!!
    #   So m = 9? Let's test!
    # Wait: even simpler! Just route U -> 2 (x)!!
    #   Check U -> 2:
    #   - Is 2 in Q* = {1, 4} U L0? NO!
    #   - Is 2 in Q2 = {0, 4} U U? NO (0 -> 1 -> 2, 2 -> 0, so 0 blocks 2)!
    #   - Does U -> 2 make U at dist <= 3 from L0?
    #     L0 - 0 - 2 - U is dist 3!! OOPS!!
    #   So route U -> z_0 (a petal vertex, NOT adjacent to 0 or q0? z_0 -> q0, not adjacent to 0,
    #   wait: if U -> z_0, then U - z_0 is dist 1, and L0 - 0 - 1 - 3 - U is dist 4,
    #   L0 - 0 - 1 - 3 - 4 - z_0 is dist 5! And is z_0 in {0, 4} U U? NO, 4 blocks z_0!
    #   And for SC: z_0 -> 4, we also need a path from 4 back to 0: add z_0 -> c1? No, we need L0 to reach 0!
    #   Route L0 -> a1 -> b1 -> c1 -> a1, and c1 -> 0 (wait: c1 -> 0 -> L0 would 2-dominate L0 if c1 in Q!
    #   Instead c1 -> 1 (q1)! If c1 -> 1, then when q1=1 in Q, c1 is blocked (c1 -> 1), so a1 or b1 is in Q:
    #   a1 -> b1 -> c1 -> 1: if b1 in Q, b1 covers c1 and 1? Wait: b1 -> c1 -> 1 covers 1, NOT 0!
    #   And if a1 in Q: a1 is adjacent to L0 (L0 -> a1), so L0 CANNOT be in Q!
    #   WAIT: if b1 in Q: b1 is NOT adjacent to L0, b1 covers c1 (dist 1) and a1 (dist 2), so Q* = {1, 4, b1} U L0!
    #   And for SC from 4 back to 0: route z_0 -> a1 (so 4 -> y_0 -> z_0 -> a1 -> b1 -> c1 -> 1 -> 2 -> 0)!
    #   CHECK dist(L0, z_0): L0 - a1 - z_0 is dist 2 (only 1 vertex z_0)!
    #   CHECK dist(L0, U): if U -> z_1 (a DIFFERENT petal vertex, dist 2 from 4, dist 5 from L0!):
    #   Let's check N^{<=3}(L0): {0, 1, 2, 3, a1, b1, c1, z_0, y_0, 4} = at most 10 vertices!
    #   Take m = 9 (actually 1, 4, b1 are IN Q*, so |N^{<=3}(L0) \ Q*| = |{0, 2, 3, a1, c1, z_0, y_0}| = 7!!)!
    #   So m = 8, r = 9 gives deficiency >= 1!!
    #   WAIT: let's check if {0, 4, a1} can avoid L0? a1 -> b1 -> c1 -> 1, doesn't cover L0; 0 covers L0,
    #   still need U (size m+1) when {0, 4} picked!
    #   Let's test m = 8, r = 9 (Wait: 5 + 2*9 + 3 + 8 + 9 = 43 vertices? Too many QKs to enumerate all!)
    #   Wait: we can make it MUCH smaller: only need |N^{<=3}(L0) \ Q*| < m!
    #   Instead of a1->b1->c1->a1, just route L0 -> a1 -> b1 -> 1 and 1 -> a1? No, if 1 -> a1 then q1 covers a1, b1!
    #   CHECK THAT!!
    #   Add just TWO vertices a1, b1:
    #     L0 -> a1, a1 -> b1, b1 -> 1, and 1 -> b1? No, oriented: 1 -> a1 (NO, then 1 is adjacent to a1, fine!),
    #     wait: 1 -> a1 -> b1 -> 2 -> 0!!
    #     Check: 1 covers a1 (dist 1) and b1 (dist 2)!! So NO extra QK vertex needed in {a1, b1}!!
    #     Check SC: L0 -> a1 -> b1 -> 2 -> 0 -> 1 -> 3 -> 4 -> y_i -> z_i -> 4;
    #     Route U -> z_0, and z_0 -> b1 (so 4 -> y_0 -> z_0 -> b1 -> 2 -> 0 — STRONGLY CONNECTED!!)!
    #     Check N^{<=3}(L0) \ Q* when Q* = {1, 4} U L0:
    #       Dist 1 from L0: {0, a1} (2)
    #       Dist 2 from L0: {1, 2, b1} \ {1} = {2, b1} (2)
    #       Dist 3 from L0: {3, z_0} (2)  [Wait: U -> z_0 -> b1 -> a1 -> L0 is dist 4!!]
    #     TOTAL |N^{<=3}(L0) \ Q*| = 6!!
    #     So m = 7, r = 8? Wait: 5 + 2 + 16 + 7 + 8 = 38 vertices, let's check if Python can enumerate or use C++!
    pass

# Test small version with m=7, r=8 in a tiny script? Wait: 2^8 = 256 petal choices, total QKs ~ 1000!
def build_sc_petal(m=7, r=8):
    # 0:v, 1:q1, 2:x, 3:w, 4:q0, 5:a1, 6:b1
    # petals: 7..7+2r-1 (y_i, z_i)
    # L0: m vertices
    # U: m+1 vertices
    n = 7 + 2 * r + m + (m + 1)
    arcs = [
        (0, 1), (1, 2), (2, 0),
        (1, 3), (3, 4),
        (1, 5), (5, 6), (6, 2), # a1=5, b1=6: 1->a1->b1->2
    ]
    cur = 7
    z0 = None
    for i in range(r):
        yi, zi = cur, cur + 1; cur += 2
        if i == 0: z0 = zi
        arcs += [(4, yi), (yi, zi), (zi, 4)]
    arcs.append((z0, 6)) # z_0 -> b1 for strong connectivity!
    L0 = list(range(cur, cur + m)); cur += m
    U  = list(range(cur, cur + m + 1)); cur += m + 1
    for u in L0: arcs += [(0, u), (u, 5)] # 0 -> L0 -> a1
    for u in U:  arcs += [(3, u), (u, z0)] # 3 -> U -> z_0
    return n, arcs

n, arcs = build_sc_petal(7, 8)
check_digraph("SC_Petal_Hd3(m=7,r=8)", n, arcs)
