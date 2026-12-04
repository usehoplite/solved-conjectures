from itertools import combinations

def make_paley(p):
    qr = set((x*x) % p for x in range(1, p))
    adj = [0] * p
    for i in range(p):
        for j in range(p):
            if i != j and (j - i) % p in qr:
                adj[i] |= (1 << j)
    return adj, qr

def compute_kings(n, adj, M):
    kings = 0
    for u in range(n):
        if not ((M >> u) & 1):
            continue
        reach = (1 << u) | (adj[u] & M)
        out1 = adj[u] & M
        for y in range(n):
            if (out1 >> y) & 1:
                reach |= (adj[y] & M)
        if (reach & M) == M:
            kings |= (1 << u)
    return kings

def check_tourn(p, adj_B, S_list):
    m = len(S_list)
    n = p + m
    p_adj, _ = make_paley(p)
    adj = [0] * n
    for i in range(p):
        adj[i] = p_adj[i]
    for k in range(m):
        z = p + k
        adj[z] |= S_list[k]
        for i in range(p):
            if not ((S_list[k] >> i) & 1):
                adj[i] |= (1 << z)
        for j in range(m):
            if (adj_B[k] >> j) & 1:
                adj[z] |= (1 << (p + j))
    G = (1 << p) - 1
    all_mask = (1 << n) - 1
    succ_G = 0
    succ_B = 0
    for v in range(n):
        Hv = all_mask & ~((1 << v) | adj[v])
        K = compute_kings(n, adj, Hv) if Hv else (1 << v)
        if K & G:
            if v < p: succ_G += 1
            else: succ_B += 1
    return succ_G, succ_B

# 1. Test ALL Z_7-equivariant B = P_7 (and its reverse) with ALL 35 3-subsets S_0
p = 7
p7, qr7 = make_paley(7)
best = (99, 99)
for rev in [False, True]:
    adj_B = [0] * 7
    for i in range(7):
        for j in range(7):
            if i != j:
                d = (j - i) % 7
                if (d in qr7) != rev:
                    adj_B[i] |= (1 << j)
    for comb in combinations(range(7), 3):
        S0 = sum(1 << x for x in comb)
        S_list = []
        for k in range(7):
            Sk = 0
            for x in comb:
                Sk |= (1 << ((x + k) % 7))
            S_list.append(Sk)
        sG, sB = check_tourn(7, adj_B, S_list)
        if (sG + sB) < sum(best):
            best = (sG, sB)
            print(f"  [Z_7, rev={rev}, S0={comb}] succ_G={sG}, succ_B={sB}")

# 2. Test 2 copies of Z_7 (m=14) and 3 copies of Z_7 (m=21) with Z_7-equivariance!
# Wait: for B = C_3[Z_7] (3 layers B_0 -> B_1 -> B_2 -> B_0, each a Z_7 copy with S_0, S_1, S_2):
# Check if we can get succ_B = 0!
print("Testing C_3[Z_7] (m=21, n=28) with Z_7-equivariant layers...")
valid_S = []
for comb in combinations(range(7), 3):
    m_mask = sum(1 << x for x in comb)
    comp = ((1 << 7) - 1) ^ m_mask
    has_src = any(((p7[i] | (1 << i)) & comp) == comp for i in range(7) if (comp >> i) & 1)
    if not has_src:
        valid_S.append(comb)

# Pick 1 representative from each Z_7-orbit of valid_S (there are 4 orbits of size 7: 28/7 = 4!)
orbits = []
seen = set()
for comb in valid_S:
    m_mask = sum(1 << x for x in comb)
    if m_mask in seen: continue
    orbits.append(comb)
    for k in range(7):
        seen.add(sum(1 << ((x + k) % 7) for x in comb))
print("Z_7 orbits of valid 3-subsets:", orbits)

# Test all 4^3 * 2^3 combinations for C_3[Z_7] (each layer is P_7 or rev(P_7), with an orbit)
best3 = (99, 99)
for o0 in orbits:
    for o1 in orbits:
        for o2 in orbits:
            for r0 in [0, 1]:
                adj_B = [0] * 21
                for L in range(3):
                    for i in range(7):
                        u = L * 7 + i
                        # layer L -> (L+1)%3
                        L2 = (L + 1) % 3
                        for j in range(7):
                            adj_B[u] |= (1 << (L2 * 7 + j))
                        # inside layer L
                        for j in range(7):
                            if i != j and (((j - i) % 7 in qr7) != bool(r0)):
                                adj_B[u] |= (1 << (L * 7 + j))
                S_list = []
                for o in (o0, o1, o2):
                    for k in range(7):
                        S_list.append(sum(1 << ((x + k) % 7) for x in o))
                sG, sB = check_tourn(7, adj_B, S_list)
                if sG + sB < sum(best3):
                    best3 = (sG, sB)
                    print(f"  [C_3[Z_7] o=({o0},{o1},{o2}) r={r0}] succ_G={sG}, succ_B={sB}")
