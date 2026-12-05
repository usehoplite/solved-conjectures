import random
from itertools import combinations, product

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

def check_thmC_and_C2(n, adj):
    inn = in_neigh(n, adj)
    thmC_verts = []
    u_star_star = []
    for u in range(n):
        Hu = set(range(n)) - ({u} | adj[u])
        Ru = inn[u] - adj[u]
        if not Ru:
            u_star_star.append(u)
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
            thmC_verts.append(u)
        if Ru <= (N_S0 & N_S1):
            u_star_star.append(u)
    u_ss_adj = None
    for a in u_star_star:
        for b in u_star_star:
            if a != b and b in adj[a]:
                u_ss_adj = (a, b)
                break
        if u_ss_adj:
            break
    return thmC_verts, u_star_star, u_ss_adj

print("=== TARGET 3: Random & structured search for Delta^-<=3 SC escaping {GID, GNID, Thm C, U**_peel} ===")
rng = random.Random(2026)

for n in [4, 5, 6, 7, 8, 9, 10]:
    sc_cnt = 0
    no_gid_gnid = 0
    esc_all = 0
    first_esc = None
    trials = 10000 if n <= 8 else 5000
    for _ in range(trials):
        adj = [set() for _ in range(n)]
        for v in range(n):
            d = rng.choice([1, 2, 2, 3, 3])
            d = min(d, n - 1)
            ins = rng.sample([x for x in range(n) if x != v], d)
            for x in ins:
                adj[x].add(v)
        if not is_sc(n, adj):
            continue
        sc_cnt += 1
        if has_gid_or_gnid(n, adj) is not None:
            continue
        no_gid_gnid += 1
        thmC, uss, uss_adj = check_thmC_and_C2(n, adj)
        if not thmC and uss_adj is None:
            esc_all += 1
            if first_esc is None:
                inn = in_neigh(n, adj)
                dmin = min(len(inn[v]) for v in range(n))
                dmax = max(len(inn[v]) for v in range(n))
                digons = sum(1 for u in range(n) for v in adj[u] if u < v and u in adj[v])
                first_esc = (n, dmin, dmax, digons, len(uss), [sorted(a) for a in adj])
    print(f"n={n:2d}: SC={sc_cnt:5d}, no-GID/GNID={no_gid_gnid:4d}, escape_all={esc_all:4d}",
          f"ex: d- in [{first_esc[1]},{first_esc[2]}], digons={first_esc[3]}, |U**|={first_esc[4]}" if first_esc else "")

print("\n=== TARGET 3b: Structured families (C_n, C_n(1,2), C_n(1,2,3)) ===")
for n in range(3, 10):
    adj = [{(i+1)%n} for i in range(n)]
    g = has_gid_or_gnid(n, adj)
    thmC, uss, uss_adj = check_thmC_and_C2(n, adj)
    print(f"C_{n}: GID/GNID={g}, ThmC={len(thmC)}, |U**|={len(uss)}, U**_adj={uss_adj}")

for n in range(5, 11):
    adj = [{(i+1)%n, (i+2)%n} for i in range(n)]
    g = has_gid_or_gnid(n, adj)
    thmC, uss, uss_adj = check_thmC_and_C2(n, adj)
    print(f"C_{n}(1,2): GID/GNID={g}, ThmC={len(thmC)}, |U**|={len(uss)}, U**_adj={uss_adj}")

for n in range(7, 12):
    adj = [{(i+1)%n, (i+2)%n, (i+3)%n} for i in range(n)]
    g = has_gid_or_gnid(n, adj)
    thmC, uss, uss_adj = check_thmC_and_C2(n, adj)
    print(f"C_{n}(1,2,3): GID/GNID={g}, ThmC={len(thmC)}, |U**|={len(uss)}, U**_adj={uss_adj}")
