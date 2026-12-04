import random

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

p7 = make_paley(7)
arcs = []
triples = []
for r in range(7):
    for u in range(7):
        if (p7[r] >> u) & 1:
            ws = [w for w in range(7) if ((p7[r] >> w) & 1) and ((p7[w] >> u) & 1)]
            w = ws[0]
            arcs.append((r, u, w))
            triples.append((1 << r) | (1 << u) | (1 << w))

m = len(arcs) # 21
n = 7 + m     # 28

# Forced arcs in K:
forced = [[0] * m for _ in range(m)]
for i, (r1, u1, w1) in enumerate(arcs):
    for j, (r2, u2, w2) in enumerate(arcs):
        if i == j: continue
        if ((triples[j] >> u1) & 1) and not ((triples[j] >> r1) & 1):
            forced[i][j] = 1

# Verify no mutual conflicts
for i in range(m):
    for j in range(i+1, m):
        assert not (forced[i][j] and forced[j][i])

# Build tournament!
rng = random.Random(42)
for trial in range(50):
    adj = [0] * n
    for i in range(7):
        adj[i] = p7[i]
    for i in range(m):
        u = 7 + i
        s = triples[i]
        adj[u] |= s
        for r in range(7):
            if not ((s >> r) & 1):
                adj[r] |= (1 << u)
    for i in range(m):
        for j in range(i+1, m):
            if forced[i][j]:
                adj[7 + i] |= (1 << (7 + j))
            elif forced[j][i]:
                adj[7 + j] |= (1 << (7 + i))
            else:
                if rng.random() < 0.5:
                    adj[7 + i] |= (1 << (7 + j))
                else:
                    adj[7 + j] |= (1 << (7 + i))
    # Verify tournament and source-free
    for i in range(n):
        for j in range(i+1, n):
            assert (((adj[i] >> j) & 1) + ((adj[j] >> i) & 1)) == 1
    sf = all(any((adj[u] >> v) & 1 for u in range(n)) for v in range(n))
    K_in = compute_K_in(n, adj)
    R_in_Kin = K_in & ((1 << 7) - 1)
    if trial == 0:
        print(f"Trial 0: sf={sf}, |K_in|={K_in.bit_count()}, R_in_Kin={[i for i in range(7) if (R_in_Kin>>i)&1]}")
        for u in range(n):
            in_u = 0
            for v in range(n):
                if (adj[v] >> u) & 1: in_u |= (1 << v)
            ks = two_kings(n, adj, in_u) & ((1 << 7) - 1)
            if ks:
                print(f"  u={u} ({'R' if u<7 else f'K{arcs[u-7]}'}) has R-kings {[i for i in range(7) if (ks>>i)&1]}")
                if u >= 12: break
    if R_in_Kin == 0 and sf:
        print(f"BOOM!!! TRIAL {trial}: R cap K_in == EMPTY on 28-vertex source-free tournament!!")
        break
