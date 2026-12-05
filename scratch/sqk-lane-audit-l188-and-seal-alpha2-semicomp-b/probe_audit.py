from fractions import Fraction
import random
from itertools import combinations

def in_neigh(n, adj):
    inn = [set() for _ in range(n)]
    for u in range(n):
        for w in adj[u]:
            inn[w].add(u)
    return inn

def is_alpha2(n, adj):
    inn = in_neigh(n, adj)
    undir = [adj[v] | inn[v] for v in range(n)]
    for a, b, c in combinations(range(n), 3):
        if b not in undir[a] and c not in undir[a] and c not in undir[b]:
            return False
    return True

def kings_and_U(n, adj):
    U = []
    K = set()
    for u in range(n):
        r2 = {u} | adj[u]
        for x in adj[u]:
            r2 |= adj[x]
        Uu = set(range(n)) - r2
        U.append(Uu)
        if not Uu:
            K.add(u)
    return K, U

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

print("=== TEST 1: Semicomplete-B alpha<=2, delta^->=2, SC, no-GID, no-GNID ===")
rng = random.Random(123)
stats = {"total": 0, "vstar_in_U_eq": 0, "vstar_in_U_proper": 0, "vstar_not_in_U": 0}
ex_case1_eq = None
ex_case1_proper = None
ex_case2 = None

for trial in range(15000):
    n = rng.choice([7, 8, 9, 10])
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            r = rng.random()
            if r < 0.45:
                adj[i].add(j)
            elif r < 0.90:
                adj[j].add(i)
            else:
                adj[i].add(j)
                adj[j].add(i)
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    rng.shuffle(pairs)
    for i, j in pairs[:rng.randint(1, n+2)]:
        oij, oji = j in adj[i], i in adj[j]
        adj[i].discard(j); adj[j].discard(i)
        if not is_alpha2(n, adj):
            if oij: adj[i].add(j)
            if oji: adj[j].add(i)
    inn = in_neigh(n, adj)
    if min(len(inn[v]) for v in range(n)) < 2:
        continue
    if not is_sc(n, adj):
        continue
    K, U = kings_and_U(n, adj)
    B = set(range(n)) - K
    if not B:
        continue
    if any(b2 not in adj[b1] and b1 not in adj[b2] for b1, b2 in combinations(B, 2)):
        continue
    if has_gid_or_gnid(n, adj) is not None:
        continue
    undir = [adj[v] | inn[v] for v in range(n)]
    for u in B:
        non_adj = set(range(n)) - undir[u] - {u}
        if len(non_adj) == 1:
            vstar = next(iter(non_adj))
            stats["total"] += 1
            if U[u] == {vstar}:
                stats["vstar_in_U_eq"] += 1
                if ex_case1_eq is None:
                    ex_case1_eq = (n, u, vstar, U[u], len(undir[u]), len(undir[vstar]), [sorted(a) for a in adj])
            elif vstar in U[u]:
                stats["vstar_in_U_proper"] += 1
                if ex_case1_proper is None:
                    ex_case1_proper = (n, u, vstar, U[u], [sorted(a) for a in adj])
            else:
                stats["vstar_not_in_U"] += 1
                if ex_case2 is None:
                    ex_case2 = (n, u, vstar, U[u], [sorted(a) for a in adj])

print("Stats:", stats)
if ex_case1_eq:
    print("Case 1 (U(u)=={v*}): n=%d, u=%d, v*=%d, U(u)=%s, |N(u)|=%d, |N(v*)|=%d" % ex_case1_eq[:6])
    n, u, vstar, Uu, _, _, adj_l = ex_case1_eq
    adj = [set(a) for a in adj_l]
    inn = in_neigh(n, adj)
    print("  N^-(v*) <= N^-(u)?", inn[vstar] <= inn[u], "N^-(v*):", inn[vstar], "N^-(u):", inn[u])
    undir = [adj[v] | inn[v] for v in range(n)]
    print("  N(u) \\ N(v*):", undir[u] - undir[vstar] - {vstar})
if ex_case1_proper:
    print("Case 1b (v* in U(u), |U(u)|>=2): n=%d, u=%d, v*=%d, U(u)=%s" % ex_case1_proper[:4])
if ex_case2:
    print("Case 2 (v* not in U(u)): n=%d, u=%d, v*=%d, U(u)=%s" % ex_case2[:4])

print("\n=== TEST 2: Check |V\\K(D)|=1 Theorem A1 ===")
cnt_a1 = 0
cnt_a1_hard = 0
for trial in range(5000):
    n = rng.choice([5, 6, 7, 8])
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            r = rng.random()
            if r < 0.48: adj[i].add(j)
            elif r < 0.96: adj[j].add(i)
            else: adj[i].add(j); adj[j].add(i)
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    rng.shuffle(pairs)
    for i, j in pairs[:rng.randint(1, n)]:
        oij, oji = j in adj[i], i in adj[j]
        adj[i].discard(j); adj[j].discard(i)
        if not is_alpha2(n, adj):
            if oij: adj[i].add(j)
            if oji: adj[j].add(i)
    inn = in_neigh(n, adj)
    if min(len(inn[v]) for v in range(n)) < 1:
        continue
    K, U = kings_and_U(n, adj)
    B = set(range(n)) - K
    if len(B) == 1:
        cnt_a1 += 1
        u = next(iter(B))
        if all(u in adj[z] for z in U[u]):
            cnt_a1_hard += 1
print(f"Found |B|=1 alpha<=2 source-free: {cnt_a1}, with all z in U(u) having z->u: {cnt_a1_hard}")
