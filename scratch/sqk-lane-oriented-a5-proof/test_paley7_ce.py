import random
from itertools import combinations

def make_paley(p):
    qr = set((x * x) % p for x in range(1, p))
    adj = [0] * p
    for i in range(p):
        for j in range(p):
            if i != j and ((j - i) % p) in qr:
                adj[i] |= (1 << j)
    return adj

def two_kings(n, adj, subset_mask):
    kings = 0
    for x in range(n):
        if not ((subset_mask >> x) & 1):
            continue
        out1 = adj[x] & subset_mask
        out2 = out1 | (1 << x)
        tmp = out1
        while tmp:
            lsb = tmp & -tmp
            y = lsb.bit_length() - 1
            out2 |= (adj[y] & subset_mask)
            tmp ^= lsb
        if (out2 & subset_mask) == subset_mask:
            kings |= (1 << x)
    return kings

def compute_K_in(n, adj):
    K_in = 0
    for u in range(n):
        in_u = 0
        for v in range(n):
            if (adj[v] >> u) & 1:
                in_u |= (1 << v)
        if in_u:
            K_in |= two_kings(n, adj, in_u)
    return K_in

# Let R = Paley_7 (vertices 0..6).
# For every r in R and u in N+_R(r), the required 3-set is {r, u} U (N+_R(r) cap N-_R(u)).
# Let's list all distinct required 3-sets!
p7 = make_paley(7)
req_sets = set()
for r in range(7):
    for u in range(7):
        if (p7[r] >> u) & 1:
            s = (1 << r) | (1 << u)
            for v in range(7):
                if ((p7[r] >> v) & 1) and ((p7[v] >> u) & 1):
                    s |= (1 << v)
            req_sets.add(s)

print(f"Paley_7: {len(req_sets)} distinct required 3-sets:")
for s in sorted(req_sets):
    print(" ", [i for i in range(7) if (s >> i) & 1], f"(size {s.bit_count()})")

# Now let's try building K!
# Suppose K has one vertex for each of the 14 required 3-sets (or all 35 3-sets of Paley_7!),
# PLUS a second layer K_top that beats ALL of K (or a tournament on K)?
# WAIT A SECOND!
# If K_top beats ALL of K (and each x in K_top beats some 3-set of R):
# Wait: for u in K, we need NO r in R cap N^-(u) to be a 2-king of T[N^-(u)]!
# Wait: if K_top -> K, then for u in K, N^-(u) contains ALL of K_top!
# And if r in R beats u, can r beat ALL of K_top? NO, if some x in K_top beats r AND beats all of R cap N^-(u) cap N^+(r) AND beats K_top cap N^+(r)!
# Wait: if K_top is a C_3 (3 vertices) where K_top -> K, and each vertex of K_top beats a 3-set of R?
# Wait: what if we put ALL 35 3-subsets of R as K (so |K| = 35), and orient K randomly or cyclically?
# Wait: even simpler! In T = R U K, if every x in K beats AT MOST 3 vertices of R,
# and we put uniform weight w(r) = 1/7 on R (and 0 on K):
# THEN EVERY x in K has w(N^+[x]) <= 3/7 < 1/2!
# We ONLY need: R cap K_in(T) == empty!
# Let's test if we can orient K (using the 14 req_sets, or all 35 3-sets, or a copy of K_1 + K_2) so that R cap K_in(T) == empty!

def test_K(k_sets, k_adj):
    m = len(k_sets)
    n = 7 + m
    adj = [0] * n
    for i in range(7):
        adj[i] = p7[i]
    for idx, s in enumerate(k_sets):
        u = 7 + idx
        # u -> s, and (R \ s) -> u
        adj[u] |= s
        for r in range(7):
            if not ((s >> r) & 1):
                adj[r] |= (1 << u)
        # arcs inside K
        adj[u] |= (k_adj[idx] << 7)
    # check tournament
    for i in range(n):
        for j in range(i+1, n):
            assert (((adj[i] >> j) & 1) + ((adj[j] >> i) & 1)) == 1
    K_in = compute_K_in(n, adj)
    R_in_Kin = K_in & ((1 << 7) - 1)
    return R_in_Kin, K_in, adj

# Test 1: all 35 3-subsets of R, random tournament on K
all3 = [sum(1 << i for i in c) for c in combinations(range(7), 3)]
rng = random.Random(42)
for trial in range(20):
    m = len(all3)
    k_adj = [0] * m
    for i in range(m):
        for j in range(i+1, m):
            if rng.random() < 0.5: k_adj[i] |= (1 << j)
            else: k_adj[j] |= (1 << i)
    r_kin, _, _ = test_K(all3, k_adj)
    if r_kin == 0:
        print(f"BOOM!! Random tournament on 35 3-sets gives R cap K_in == EMPTY!! (trial {trial})")
        break
else:
    print("35 3-sets random K: R_in_Kin was nonzero; trying 2-layer K (K_top -> K_bot)...")
    # WAIT: What if K has TWO layers: K_top (35 vertices) -> K_bot (35 vertices), or K_top is Paley_7-symmetric?
    # Wait: if K_top -> K_bot, then for u in K_bot, N^-(u) contains ALL 35 vertices of K_top!
    # Wait: what about u in K_top?! For u in K_top, N^-(u) cap K is ONLY inside K_top!
    # Let's check WHICH vertices of R are in K_in(T) for the 35-set random tournament!
    r_kin, _, adj = test_K(all3, k_adj)
    print("  R_in_Kin =", [i for i in range(7) if (r_kin >> i) & 1])
    # Check WHICH u caused r in R to be a 2-king of N^-(u)!
    n = 7 + len(all3)
    for u in range(n):
        in_u = 0
        for v in range(n):
            if (adj[v] >> u) & 1: in_u |= (1 << v)
        ks = two_kings(n, adj, in_u) & ((1 << 7) - 1)
        if ks:
            print(f"    u={u} ({'R' if u<7 else 'K'}) has R-kings {[i for i in range(7) if (ks>>i)&1]}")
            break
