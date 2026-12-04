import itertools
from collections import deque

def make_digraph(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        if u != v:
            out[u] |= (1 << v)
            inn[v] |= (1 << u)
    return n, out, inn

def all_qks(n, out, inn):
    reach2 = [0] * n
    adj = [0] * n
    for i in range(n):
        r = (1 << i) | out[i]
        o = out[i]
        while o:
            j = (o & -o).bit_length() - 1
            o &= o - 1
            r |= out[j]
        reach2[i] = r
        adj[i] = (1 << i) | out[i] | inn[i]
    all_mask = (1 << n) - 1
    res = []

    def dfs(v, cur, cov, avail):
        if cov == all_mask:
            res.append(cur)
        if v >= n:
            return
        rem = avail & (~((1 << v) - 1))
        if cov != all_mask:
            mc = cov
            t = rem
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                mc |= reach2[u]
            if mc != all_mask:
                return
        if not rem:
            return
        u = (rem & -rem).bit_length() - 1
        dfs(u + 1, cur | (1 << u), cov | reach2[u], avail & ~adj[u])
        dfs(u + 1, cur, cov, avail & ~(1 << u))

    dfs(0, 0, 0, all_mask)
    return res

def max_matching(n, q_mask, nb):
    match_r = [-1] * n
    vmq = ((1 << n) - 1) & ~q_mask
    def aug(u, vis):
        cand = nb[u] & vmq & ~vis[0]
        while cand:
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            vis[0] |= (1 << v)
            if match_r[v] == -1 or aug(match_r[v], vis):
                match_r[v] = u
                return True
        return False
    m = 0
    qm = q_mask
    while qm:
        u = (qm & -qm).bit_length() - 1
        qm &= qm - 1
        if aug(u, [0]):
            m += 1
    return m

def is_sc(n, out, inn):
    all_m = (1 << n) - 1
    for adj in (out, inn):
        vis = 1
        q = 1
        while q:
            u = (q & -q).bit_length() - 1
            q &= q - 1
            nxt = adj[u] & ~vis
            vis |= nxt
            q |= nxt
        if vis != all_m:
            return False
    return True

def analyze(name, n, arcs):
    n, out, inn = make_digraph(n, arcs)
    sf = all(inn[i] != 0 for i in range(n))
    skf = all(out[i] != 0 for i in range(n))
    ori = all((out[i] & inn[i]) == 0 for i in range(n))
    sc = is_sc(n, out, inn)
    qks = all_qks(n, out, inn)
    min_sz = min(bin(q).count('1') for q in qks)

    nb_h1 = inn[:]
    nb_h2 = [out[i] | inn[i] for i in range(n)]
    nb_h3 = [0] * n
    nb_hd3 = [0] * n
    for i in range(n):
        o2 = out[i]
        t = out[i]
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            o2 |= out[j]
        nb_h3[i] = (inn[i] | o2) & ~(1 << i)
        d1 = nb_h2[i]
        d2 = d1
        t = d1
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            d2 |= nb_h2[j]
        d3 = d2
        t = d2
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            d3 |= nb_h2[j]
        nb_hd3[i] = d3 & ~(1 << i)

    def check(nb):
        any_ok = False
        all_min_ok = True
        best_def = 999
        for q in qks:
            sz = bin(q).count('1')
            m = max_matching(n, q, nb)
            best_def = min(best_def, sz - m)
            if m == sz:
                any_ok = True
            elif sz == min_sz:
                all_min_ok = False
        return any_ok, all_min_ok, best_def

    h1 = check(nb_h1)
    h2 = check(nb_h2)
    h3 = check(nb_h3)
    hd3 = check(nb_hd3)
    print(f"{name}: n={n}, min_qk={min_sz} (tight={min_sz==n//2}), #qks={len(qks)}, sf={sf}, sink_free={skf}, ori={ori}, SC={sc}")
    print(f"  H1(in):  any={h1[0]}, all_min={h1[1]}, best_def={h1[2]}")
    print(f"  H2(adj): any={h2[0]}, all_min={h2[1]}, best_def={h2[2]}")
    print(f"  H3(in+2out): any={h3[0]}, all_min={h3[1]}, best_def={h3[2]}")
    print(f"  Hd3(udist3): any={hd3[0]}, all_min={hd3[1]}, best_def={hd3[2]}")

# 1. Sink-free oriented family: C3 core (0->1->2->0) + k leaves L_i per core + C3 tail (x->y->z->x), L_i -> x
for k in [1, 2, 3, 4]:
    n = 3 + 3*k + 3
    arcs = [(0,1), (1,2), (2,0)]
    x, y, z = 3 + 3*k, 3 + 3*k + 1, 3 + 3*k + 2
    arcs += [(x,y), (y,z), (z,x)]
    for i in range(3):
        for j in range(k):
            v = 3 + i*k + j
            arcs.append((i, v))
            arcs.append((v, x))
    analyze(f"SinkFree_Ori_T{k}+C3", n, arcs)

# 2. Try even smaller sink-free oriented for H1: k=1 with C2? (digon) -> n=8!
# With C3 tail and k=1 -> n=9!
# Wait: with k=1, H1 failed on T_1 (n=6)! Does SinkFree_Ori_T1+C3 (n=9) fail H1?!
# Let's also try making it STRONGLY CONNECTED!
# Idea: Two-layer barrier! Core 0->1->2->0, i -> M_i (1 vertex) -> L_i (k vertices) -> x -> y -> z -> x, and z -> 0?
# Wait: if we have core 0->1->2->0, i -> L_i, L_i -> x -> y -> z -> 0...
# What if instead of pointing z -> 0, we have a 2-vertex return or make x->y->z->w->0?
for extra_return in [
    ("z->0", [(lambda x,y,z: (z, 0))]),
]:
    pass

# Test SC gadget: core C3 (0->1->2->0), L_i (k=2), tail x->y->z->x, return arc z->w->0?
# Wait: even better, what if L_i -> x -> y -> z -> x, and we attach a 2-step bridge from z to core,
# OR use a 2-step barrier before L_i?
for k in [2, 3]:
    # Core 0->1->2->0, L_i (size k), tail x->y->z->x, L_i -> x, and z -> 0
    n = 3 + 3*k + 3
    arcs = [(0,1), (1,2), (2,0)]
    x, y, z = 3 + 3*k, 3 + 3*k + 1, 3 + 3*k + 2
    arcs += [(x,y), (y,z), (z,x), (z,0)]
    for i in range(3):
        for j in range(k):
            v = 3 + i*k + j
            arcs.append((i, v))
            arcs.append((v, x))
    analyze(f"SC_attempt1_k{k} (z->0)", n, arcs)

# What if we attach a 2-layer sink-free strongly connected digraph:
# Core C3 (0->1->2->0) + L_i (size k) + M_i (size 1) where i -> L_i -> x -> y -> z -> x,
# wait: why did z->0 create QK {z, 1}? Because z reached L_0 in 2 steps!
# What if z points to ALL of L_0? No, then z reaches L_0 in 1 step!
# What if we use TWO C3 cores? Core A (0,1,2) with L_i -> x (in Core B: 3,4,5) and Core B has M_j -> 0 (in Core A)?!
# WAIT A SECOND!! CHECK THAT!!
# Core A: 0->1->2->0, i -> L_i (size k), L_i -> Core B?
# If ALL L_i -> 3 (in Core B: 3->4->5->3), and Core B has M_j (size k), ALL M_j -> 0 (in Core A):
# Wait: then 3 reaches 4,5,M_0,M_1 in <=2 steps, and M_0 reaches 0 in 1 step!
# Let's test it!
for k in [2, 3]:
    # Core A: 0,1,2; L_0,L_1,L_2 (size k each) -> 3
    # Core B: 3,4,5; M_0,M_1,M_2 (size k each) -> 0
    n = 6 + 6*k
    arcs = [(0,1),(1,2),(2,0), (3,4),(4,5),(5,3)]
    for i in range(3):
        for j in range(k):
            v = 6 + i*k + j
            arcs += [(i, v), (v, 3)]
            w = 6 + 3*k + i*k + j
            arcs += [(3+i, w), (w, 0)]
    analyze(f"SC_TwinC3_k{k}", n, arcs)

print("\n--- TESTING STRONGLY CONNECTED ORIENTED BRIDGE FAMILY ---")
for k in [1, 2, 3, 4]:
    # Core 0->1->2->0, i -> L_i (size k), L_i -> x, tail x->y->z->x, bridge b: z->b, b->0, 1->b, 2->b
    n = 3 + 3*k + 4
    arcs = [(0,1), (1,2), (2,0)]
    x, y, z, b = 3 + 3*k, 3 + 3*k + 1, 3 + 3*k + 2, 3 + 3*k + 3
    arcs += [(x,y), (y,z), (z,x), (z,b), (b,0), (1,b), (2,b)]
    for i in range(3):
        for j in range(k):
            v = 3 + i*k + j
            arcs.append((i, v))
            arcs.append((v, x))
    analyze(f"SC_Bridge_T{k}", n, arcs)
