import random
from itertools import product

def in_neigh(n, adj):
    inn = [set() for _ in range(n)]
    for u in range(n):
        for w in adj[u]:
            inn[w].add(u)
    return inn

def is_sc(n, adj):
    for s in range(n):
        vis = {s}
        stack = [s]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in vis:
                    vis.add(y)
                    stack.append(y)
        if len(vis) < n:
            return False
    return True

def sources_sub(verts, adj):
    vset = set(verts)
    indeg = {v: 0 for v in verts}
    for u in verts:
        for w in adj[u]:
            if w in vset:
                indeg[w] += 1
    return {v for v in verts if indeg[v] == 0}

def has_gid_or_gnid(n, adj):
    inn = in_neigh(n, adj)
    undir = [adj[v] | inn[v] for v in range(n)]
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            sf = all(len(inn[w] - {v}) >= 1 for w in range(n) if w != v)
            if not sf:
                continue
            if v in adj[u]:
                if (inn[u] - {v}) <= inn[v]:
                    return ("GID", u, v)
            elif u not in adj[v]:
                if inn[u] <= inn[v] and undir[v] <= undir[u]:
                    return ("GNID", u, v)
    return None

def check_closures(n, adj):
    inn = in_neigh(n, adj)
    thmC = []
    thmC_swap = []
    u_ss = []
    for u in range(n):
        Hu = set(range(n)) - ({u} | adj[u])
        Ru = inn[u] - adj[u]
        if not Ru:
            u_ss.append(u)
            continue
        S0 = sources_sub(Hu, adj)
        N_S0 = set()
        for s in S0:
            N_S0 |= (adj[s] & Hu)
        H_no_S0 = Hu - S0
        S1 = sources_sub(H_no_S0, adj)
        N_S1 = set()
        for s in S1:
            N_S1 |= (adj[s] & H_no_S0)
        if (Ru & S0) and (Ru <= (S0 | N_S1)):
            thmC.append(u)
        if Ru <= (N_S0 & N_S1):
            u_ss.append(u)
        # New Theorem C-Swap:
        # Ru <= N_S0, Ru cap S1 != empty, and every s0 in S0 is 2-reached in D from S1
        if (Ru <= N_S0) and (Ru & S1):
            reach1_S1 = set(S1)
            for s in S1:
                reach1_S1 |= adj[s]
            reach2_S1 = set(reach1_S1)
            for x in reach1_S1:
                reach2_S1 |= adj[x]
            if S0 <= reach2_S1:
                thmC_swap.append(u)
    u_ss_adj = any(b in adj[a] for a in u_ss for b in u_ss if a != b)
    return bool(thmC), bool(thmC_swap), u_ss_adj, u_ss

print("=== EXHAUSTIVE n=2, 3, 4 ALL SC DIGRAPHS (Delta^- <= 3) ===")
for n in [2, 3, 4]:
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    sc_cnt = 0
    esc_l188 = 0
    esc_with_swap = 0
    esc_dmin2 = 0
    ex_esc = []
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(n)]
        for bit, (u, v) in enumerate(pairs):
            if (mask >> bit) & 1:
                adj[u].add(v)
        inn = in_neigh(n, adj)
        if max(len(inn[v]) for v in range(n)) > 3:
            continue
        if min(len(inn[v]) for v in range(n)) < 1:
            continue
        if not is_sc(n, adj):
            continue
        sc_cnt += 1
        if has_gid_or_gnid(n, adj) is not None:
            continue
        c, cs, uss_adj, uss = check_closures(n, adj)
        if not c and not uss_adj:
            esc_l188 += 1
            if not cs:
                esc_with_swap += 1
            if min(len(inn[v]) for v in range(n)) >= 2:
                esc_dmin2 += 1
            if len(ex_esc) < 5:
                ex_esc.append(([sorted(a) for a in adj], cs, min(len(inn[v]) for v in range(n))))
    print(f"n={n}: SC={sc_cnt}, esc_L188={esc_l188}, esc_with_Cswap={esc_with_swap}, esc_L188(d->=2)={esc_dmin2}")
    for adj_l, cs, dm in ex_esc[:3]:
        print(f"   ex (d->={dm}, Cswap={cs}): {adj_l}")

print("\n=== BENCHMARK: Random Delta^-<=3 SC digraphs (n=6..10) ===")
rng = random.Random(2026)
for n in [6, 7, 8, 9, 10]:
    sc_cnt = 0
    no_gg = 0
    hit_C = 0
    hit_uss = 0
    esc_l188 = 0
    hit_Cswap_on_esc = 0
    for _ in range(4000):
        adj = [set() for _ in range(n)]
        for v in range(n):
            d = rng.choice([1, 2, 2, 3, 3])
            for x in rng.sample([i for i in range(n) if i != v], d):
                adj[x].add(v)
        if not is_sc(n, adj):
            continue
        sc_cnt += 1
        if has_gid_or_gnid(n, adj) is not None:
            continue
        no_gg += 1
        c, cs, uss_adj, _ = check_closures(n, adj)
        if c: hit_C += 1
        if uss_adj: hit_uss += 1
        if not c and not uss_adj:
            esc_l188 += 1
            if cs:
                hit_Cswap_on_esc += 1
    print(f"n={n:2d}: SC={sc_cnt:4d}, no-GID/GNID={no_gg:4d}, ThmC={hit_C:4d}, U**_adj={hit_uss:3d}, esc_L188={esc_l188:4d}, NEW_Cswap_on_esc={hit_Cswap_on_esc:3d}")
