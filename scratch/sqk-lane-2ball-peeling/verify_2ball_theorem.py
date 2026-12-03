import random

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

def verify_on_digraph(n, adj):
    in_adj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= lsb
    # Compute |N^{--}[w]| for all w
    nmm_sz = [0] * n
    for w in range(n):
        m = in_adj[w] | (1 << w)
        x = in_adj[w]
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            m |= in_adj[v]
            x ^= lsb
        nmm_sz[w] = m.bit_count()

    qks = all_qks(n, adj)
    L_mask = 0
    for q, n1 in qks:
        L_mask |= q
    ell = L_mask.bit_count()
    rV = max(n1.bit_count() for q, n1 in qks)
    rL = max((n1 & L_mask).bit_count() for q, n1 in qks)
    delta_plus = min(adj[u].bit_count() for u in range(n))
    K = max(nmm_sz)

    # Check Theorem 1 (global): rV >= n * delta_plus / (K + 2 * delta_plus)
    if K + 2 * delta_plus > 0:
        assert rV * (K + 2 * delta_plus) >= n * delta_plus, f"Global bound failed!"

    # Check per-QK sum inequality on V and on L:
    for q, n1 in qks:
        open_out = n1 & ~q
        # N^-(q)
        n_in_q = 0
        m = q
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            n_in_q |= in_adj[u]
            m ^= lsb
        # min d^+(q) over q in Q
        min_dq = min(adj[u].bit_count() for u in range(n) if (q >> u) & 1)
        lhs = max(n - 2 * rV + n1.bit_count(), 0) * min_dq
        rhs = sum(nmm_sz[w] for w in range(n) if (open_out >> w) & 1)
        assert lhs <= rhs, f"Per-QK V inequality failed: {lhs} > {rhs}"

        # Eligible-set version
        open_out_L = open_out & L_mask
        min_dq_L = min((adj[u] & L_mask).bit_count() for u in range(n) if (q >> u) & 1)
        lhs_L = max(ell - 2 * rL + (n1 & L_mask).bit_count(), 0) * min_dq_L
        # N^{--}_{D[L]}[w]
        rhs_L = 0
        m = open_out_L
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            s = (in_adj[w] & L_mask) | (1 << w)
            x = in_adj[w] & L_mask
            while x:
                l2 = x & -x
                v = l2.bit_length() - 1
                s |= (in_adj[v] & L_mask)
                x ^= l2
            rhs_L += s.bit_count()
            m ^= l2 if False else lsb
        assert lhs_L <= rhs_L, f"Per-QK L inequality failed: {lhs_L} > {rhs_L}"

    return len(qks)

total_qks = 0
tested = 0
for n in range(3, 10):
    for _ in range(150):
        p = random.choice([0.15, 0.3, 0.5, 0.7])
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and random.random() < p:
                    adj[u] |= (1 << v)
        total_qks += verify_on_digraph(n, adj)
        tested += 1

print(f"Verified Theorem 1 (global + per-QK on V and L) on {tested} random digraphs ({total_qks} QKs): ALL PASSED!")
