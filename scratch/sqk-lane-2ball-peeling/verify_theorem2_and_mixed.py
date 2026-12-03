import random
import math

def all_qks(n, adj):
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= lsb
    undir = [adj[u] | in_adj[u] for u in range(n)]
    qks = []
    def bt(idx, cur_mask, forbidden):
        if idx == n:
            if cur_mask == 0:
                return
            n1 = cur_mask
            m = cur_mask
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                n1 |= adj[u]
                m ^= lsb
            n2 = n1
            m = n1 & ~cur_mask
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                n2 |= adj[u]
                m ^= lsb
            if n2 == full:
                qks.append((cur_mask, n1))
            return
        bt(idx + 1, cur_mask, forbidden)
        if not (forbidden & (1 << idx)):
            bt(idx + 1, cur_mask | (1 << idx), forbidden | undir[idx] | (1 << idx))
    bt(0, 0, 0)
    return qks

def max_nmm(n, adj, mask):
    in_adj = [0] * n
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        x = adj[u] & mask
        while x:
            l2 = x & -x
            v = l2.bit_length() - 1
            in_adj[v] |= (1 << u)
            x ^= l2
        m ^= lsb
    best = 0
    m = mask
    while m:
        lsb = m & -m
        w = lsb.bit_length() - 1
        s = in_adj[w] | (1 << w)
        x = in_adj[w]
        while x:
            l2 = x & -x
            v = l2.bit_length() - 1
            s |= in_adj[v]
            x ^= l2
        best = max(best, s.bit_count())
        m ^= lsb
    return best

# 1. Verify Theorem 2 (degree-free bound on V and on L) + Low-out-degree N^+-deletion proof step by step
tested = 0
max_ratio_V = 0.0
max_ratio_L = 0.0
for n in range(3, 10):
    for _ in range(150):
        p = random.choice([0.1, 0.25, 0.5, 0.75])
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and random.random() < p:
                    adj[u] |= (1 << v)
        full = (1 << n) - 1
        qks = all_qks(n, adj)
        L_mask = 0
        for q, _ in qks:
            L_mask |= q
        ell = L_mask.bit_count()
        rV = max(n1.bit_count() for _, n1 in qks)
        rL = max((n1 & L_mask).bit_count() for _, n1 in qks)
        KV = max_nmm(n, adj, full)
        KL = max_nmm(n, adj, L_mask)

        lbV = n / (2 * math.sqrt(KV) + 3)
        lbL = ell / (2 * math.sqrt(KL) + 3)
        assert rV + 1e-9 >= lbV, f"Thm 2 V failed: {rV} < {lbV}"
        assert rL + 1e-9 >= lbL, f"Thm 2 L failed: {rL} < {lbL}"

        # Also verify the exact integer-delta deletion bound for delta = ceil(sqrt(KV))
        delta = math.ceil(math.sqrt(KV))
        rem = full
        z_list = []
        while rem:
            low = [u for u in range(n) if ((rem >> u) & 1) and (adj[u] & rem).bit_count() < delta]
            if not low:
                break
            z = low[0]
            z_list.append(z)
            rem &= ~((adj[z] & rem) | (1 << z))
        assert len(z_list) <= rV, f"t = {len(z_list)} > rV = {rV}!"
        assert rem.bit_count() >= n - rV * delta
        assert rV * (delta * delta + 2 * delta + KV) >= n * delta

        max_ratio_V = max(max_ratio_V, lbV / rV)
        max_ratio_L = max(max_ratio_L, lbL / rL)
        tested += 1

print(f"Verified Theorem 2 (degree-free V and L + exact deletion proof) on {tested} random digraphs: ALL PASSED!")
print(f"Max lbV/rV = {max_ratio_V:.4f}, Max lbL/rL = {max_ratio_L:.4f}")

# 2. Verify the explicit 3-layer mixed d-regular obstruction T_3(m, d):
# S (m blocks of size d) --rand d-reg--> Z (m blocks of size d) --K_{d,d}--> Y (m blocks of size d) --K_{d,d}--> S
print("\n=== Explicit 3-layer mixed d-regular family T_3(m, d) ===")
for m, d in [(6, 6), (8, 8), (10, 10)]:
    N_layer = m * d
    n = 3 * N_layer
    adj = [0] * n
    in_adj = [0] * n
    # Indices: S = [0, N_layer), Z = [N_layer, 2*N_layer), Y = [2*N_layer, 3*N_layer)
    # Random d-regular bipartite S -> Z via d random permutations
    for _ in range(d):
        perm = list(range(N_layer))
        random.shuffle(perm)
        for i in range(N_layer):
            u = i
            v = N_layer + perm[i]
            adj[u] |= (1 << v)
            in_adj[v] |= (1 << u)
    # Z_b -> Y_b complete K_{d,d} and Y_b -> S_b complete K_{d,d}
    for b in range(m):
        for i in range(d):
            z = N_layer + b * d + i
            y = 2 * N_layer + b * d + i
            for j in range(d):
                y2 = 2 * N_layer + b * d + j
                s2 = b * d + j
                adj[z] |= (1 << y2)
                in_adj[y2] |= (1 << z)
                adj[y] |= (1 << s2)
                in_adj[s2] |= (1 << y)

    # Measure |N^{--}[w]| in S, Z, Y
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

    # Run N^+-deletion peeling with threshold K = 3 * d
    K = 3 * d
    rem = full
    peeled = 0
    while rem:
        found = -1
        x = rem
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            if nmm_of(u, rem) < K:
                found = u
                break
            x ^= lsb
        if found == -1:
            break
        peeled += 1
        rem &= ~((adj[found] & rem) | (1 << found))

    print(f"T_3(m={m}, d={d}), n={n}: max_N-- in S={max(nmm_S)} (<=2d+1={2*d+1}), "
          f"min_N-- in Z={min(nmm_Z)}, min_N-- in Y={min(nmm_Y)} (layer size={N_layer}); "
          f"peeling(K={K}): peeled={peeled}, remaining={rem.bit_count()}")
