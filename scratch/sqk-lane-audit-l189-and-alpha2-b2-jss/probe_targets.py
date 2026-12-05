import random
from fractions import Fraction
from itertools import combinations

def kings_and_U(n, adj):
    # adj[u] is bitmask of N^+(u)
    all_v = (1 << n) - 1
    U = []
    K = []
    for u in range(n):
        r1 = (1 << u) | adj[u]
        r2 = r1
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            r2 |= adj[v]
            m ^= lsb
        uncov = all_v ^ r2
        U.append(uncov)
        if uncov == 0:
            K.append(u)
    return K, U

def is_alpha_le_2(n, adj):
    und = [adj[u] for u in range(n)]
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                und[v] |= (1 << u)
    # Check no independent triple
    for a in range(n):
        non_a = ((1 << n) - 1) ^ und[a] ^ (1 << a)
        m = non_a >> (a + 1)
        while m:
            lsb = m & -m
            b = a + 1 + lsb.bit_length() - 1
            non_ab = non_a & (((1 << n) - 1) ^ und[b] ^ (1 << b))
            if non_ab >> (b + 1):
                return False
            m ^= lsb
    return True

def in_masks(n, adj):
    inm = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            inm[v] |= (1 << u)
            m ^= lsb
    return inm

def has_gid(n, adj):
    inm = in_masks(n, adj)
    for z in range(n):
        for u in range(n):
            if z != u and ((adj[z] >> u) & 1):
                if (inm[z] & ~inm[u]) == 0:
                    return (z, u)
    return None

def has_gnid(n, adj):
    inm = in_masks(n, adj)
    und = [adj[u] | inm[u] for u in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and not ((und[u] >> v) & 1):
                # u, v non-adjacent; N^-(u) <= N^-(v) and N(v) <= N(u)
                if (inm[u] & ~inm[v]) == 0 and (und[v] & ~und[u]) == 0:
                    return (u, v)
    return None

def is_semicomplete_set(S, adj):
    for i in range(len(S)):
        for j in range(i + 1, len(S)):
            u, v = S[i], S[j]
            if not (((adj[u] >> v) & 1) or ((adj[v] >> u) & 1)):
                return False
    return True

# 1. Test Corollary 2.2 GID non-heredity:
# Find a source-free alpha<=2, delta^->=2 digraph D with semicomplete |B(D)|<=2
# that has a GID pair (z, u) where D-u has delta^-(D-u)==1 OR non-semicomplete B(D-u) with |B(D-u)|>=3!
random.seed(42)
found_nonhered = None
for trial in range(50000):
    n = random.randint(6, 9)
    # Build alpha<=2 digraph: start from complement of triangle-free graph (e.g. bipartite complement = 2 cliques + cross edges)
    k = random.randint(2, n - 2)
    adj = [0] * n
    # clique on 0..k-1 and k..n-1
    for a in range(k):
        for b in range(a + 1, k):
            r = random.random()
            if r < 0.45: adj[a] |= (1 << b)
            elif r < 0.90: adj[b] |= (1 << a)
            else: adj[a] |= (1 << b); adj[b] |= (1 << a)
    for a in range(k, n):
        for b in range(a + 1, n):
            r = random.random()
            if r < 0.45: adj[a] |= (1 << b)
            elif r < 0.90: adj[b] |= (1 << a)
            else: adj[a] |= (1 << b); adj[b] |= (1 << a)
    for a in range(k):
        for b in range(k, n):
            r = random.random()
            if r < 0.25: adj[a] |= (1 << b)
            elif r < 0.50: adj[b] |= (1 << a)
            elif r < 0.55: adj[a] |= (1 << b); adj[b] |= (1 << a)
    inm = in_masks(n, adj)
    if min(x.bit_count() for x in inm) < 2:
        continue
    K, U = kings_and_U(n, adj)
    B = [v for v in range(n) if U[v] != 0]
    if len(B) > 2 or not is_semicomplete_set(B, adj):
        continue
    # check GID (z, u) with u in B and V \ N[u] == empty
    und = [adj[v] | inm[v] for v in range(n)]
    all_v = (1 << n) - 1
    for u in B:
        if (und[u] | (1 << u)) == all_v:
            # u is adjacent to all vertices! Check D - u
            verts = [v for v in range(n) if v != u]
            idx = {v: i for i, v in enumerate(verts)}
            adj2 = [0] * (n - 1)
            for v in verts:
                for w in verts:
                    if (adj[v] >> w) & 1:
                        adj2[idx[v]] |= (1 << idx[w])
            inm2 = in_masks(n - 1, adj2)
            dmin2 = min(x.bit_count() for x in inm2)
            K2, U2 = kings_and_U(n - 1, adj2)
            B2 = [v for v in range(n - 1) if U2[v] != 0]
            if len(B2) >= 3 and not is_semicomplete_set(B2, adj2):
                found_nonhered = (n, adj, B, u, dmin2, B2)
                break
    if found_nonhered:
        break

if found_nonhered:
    n, adj, B, u, dmin2, B2 = found_nonhered
    print(f"[COR 2.2 NON-HEREDITY WITNESS] n={n}, B(D)={B}, u={u} (V\\N[u]=empty), dmin(D-u)={dmin2}, |B(D-u)|={len(B2)} (NON-semicomplete!)")
else:
    print("[COR 2.2] No non-heredity witness found in 50k random trials")

# 2. Sample 1,000 non-adjacent |B|=2 with U(u1) cap U(u2) != empty!
samples = []
no_gid_count = 0
no_gid_d2_count = 0
no_gid_gnid_d2_count = 0
max_Z = 0
z_gid_count = 0
for trial in range(300000):
    if len(samples) >= 1000:
        break
    n = random.randint(5, 10)
    # To get non-adj B={u1, u2} with U(u1) cap U(u2) != empty:
    # u1 = 0, u2 = 1 non-adjacent. Every other vertex adjacent to 0 or 1.
    # Let Z be a non-empty subset of 2..n-1 with no arcs from {0,1} to Z, and N^-(Z) disjoint from N^+(0) U N^+(1).
    k = random.randint(2, n - 2)
    # Partition 2..n-1 into two cliques (or random alpha<=2 with 0,1 non-adj)
    # Actually simplest: 0 is in clique A, 1 is in clique B (disjoint from A), A and B are cliques, plus cross edges (except 0-1)!
    # Wait: in a complement of bipartite graph, 0 in A, 1 in B, all pairs in A adjacent, all pairs in B adjacent, cross edges arbitrary except no 0-1!
    adj = [0] * n
    A = [0] + list(range(2, k + 1))
    Bp = [1] + list(range(k + 1, n))
    for cl in (A, Bp):
        for i in range(len(cl)):
            for j in range(i + 1, len(cl)):
                a, b = cl[i], cl[j]
                r = random.random()
                if r < 0.45: adj[a] |= (1 << b)
                elif r < 0.90: adj[b] |= (1 << a)
                else: adj[a] |= (1 << b); adj[b] |= (1 << a)
    for a in A:
        for b in Bp:
            if a == 0 and b == 1:
                continue
            r = random.random()
            if r < 0.25: adj[a] |= (1 << b)
            elif r < 0.50: adj[b] |= (1 << a)
            elif r < 0.55: adj[a] |= (1 << b); adj[b] |= (1 << a)
    inm = in_masks(n, adj)
    if min(x.bit_count() for x in inm) < 1:
        continue
    K, U = kings_and_U(n, adj)
    B = [v for v in range(n) if U[v] != 0]
    if len(B) != 2:
        continue
    u1, u2 = B
    if ((adj[u1] >> u2) & 1) or ((adj[u2] >> u1) & 1):
        continue
    Z = U[u1] & U[u2]
    if Z == 0:
        continue
    dmin = min(x.bit_count() for x in inm)
    g = has_gid(n, adj)
    gn = has_gnid(n, adj)
    samples.append((n, adj, u1, u2, Z, dmin, g, gn))
    if g is None:
        no_gid_count += 1
        if dmin >= 2:
            no_gid_d2_count += 1
            if gn is None:
                no_gid_gnid_d2_count += 1
    if Z.bit_count() > max_Z:
        max_Z = Z.bit_count()

print(f"\n[NON-ADJ |B|=2, Z!=empty] Collected {len(samples)} samples:")
print(f"  dmin>=2: {sum(1 for s in samples if s[5] >= 2)}")
print(f"  no-GID: {no_gid_count}, no-GID & dmin>=2: {no_gid_d2_count}, no-GID & no-GNID & dmin>=2: {no_gid_gnid_d2_count}")
print(f"  max |Z|: {max_Z}")
