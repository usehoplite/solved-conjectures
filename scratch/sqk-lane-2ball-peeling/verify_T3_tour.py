import random

def test_T3_tour(m, d):
    # d even, say d = 2*h
    h = d // 2
    N_layer = m * d
    n = 3 * N_layer
    adj = [0] * n
    in_adj = [0] * n
    def add_arc(u, v):
        if u != v and not ((adj[u] >> v) & 1):
            adj[u] |= (1 << v)
            in_adj[v] |= (1 << u)

    # Inside each block S_b, Z_b, Y_b (size d): regular circulant tournament of out-degree h-1 or h
    for layer in range(3):
        base_l = layer * N_layer
        for b in range(m):
            base = base_l + b * d
            for i in range(d):
                for s in range(1, h + 1):
                    add_arc(base + i, base + (i + s) % d)

    # S -> Z: random h-regular bipartite
    for _ in range(h):
        perm = list(range(N_layer))
        random.shuffle(perm)
        for i in range(N_layer):
            add_arc(i, N_layer + perm[i])

    # Z_b -> Y_b: h-regular bipartite within block b; Y_b -> S_b: h-regular bipartite within block b
    for b in range(m):
        for i in range(d):
            for s in range(h):
                add_arc(N_layer + b * d + i, 2 * N_layer + b * d + (i + s) % d)
                add_arc(2 * N_layer + b * d + i, b * d + (i + s) % d)

    def nmm_of(w, mask):
        s = (in_adj[w] & mask) | (1 << w)
        x = in_adj[w] & mask
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            s |= (in_adj[v] & mask)
            x ^= lsb
        return s.bit_count()

    full = (1 << n) - 1
    nmm_S = [nmm_of(u, full) for u in range(N_layer)]
    nmm_Z = [nmm_of(N_layer + u, full) for u in range(N_layer)]
    nmm_Y = [nmm_of(2 * N_layer + u, full) for u in range(N_layer)]

    # Peeling with threshold K = 4 * d
    K = 4 * d
    rem = full
    peeled = 0
    while rem:
        # Pick vertex with |N^{--}_{rem}[u]| < K and max out-degree in rem
        best_u = -1
        best_deg = -1
        x = rem
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            if nmm_of(u, rem) < K:
                deg = (adj[u] & rem).bit_count()
                if deg > best_deg:
                    best_deg = deg
                    best_u = u
            x ^= lsb
        if best_u == -1:
            break
        peeled += 1
        rem &= ~((adj[best_u] & rem) | (1 << best_u))

    print(f"T_3^tour(m={m}, d={d}), n={n}, n^(2/3)={n**(2/3):.1f}: "
          f"max_N--(S)={max(nmm_S)} (<=3d={3*d}), min_N--(Z)={min(nmm_Z)}, min_N--(Y)={min(nmm_Y)}; "
          f"peeling(K={K}): t={peeled} (<< n^(2/3)!), remaining={rem.bit_count()}")

for m, d in [(6, 12), (8, 16), (10, 20)]:
    test_T3_tour(m, d)
