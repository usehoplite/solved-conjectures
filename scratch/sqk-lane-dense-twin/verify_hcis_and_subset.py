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
            if n1 == full:
                qks.append((cur_mask, n1))
                return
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
    return qks, in_adj

def greedy_hcis(verts_mask, n, adj, in_adj):
    """Find independent set J in D[verts_mask] with |N^+_{D[W]}[J]| >= (|W| + |J|)/2."""
    U = verts_mask
    J = 0
    while U:
        best_v = -1
        best_diff = -10**9
        m = U
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            n_out = ((adj[v] & U) | (1 << v)).bit_count()
            n_undir = (((adj[v] | in_adj[v]) & U) | (1 << v)).bit_count()
            diff = 2 * n_out - n_undir
            if diff > best_diff:
                best_diff = diff
                best_v = v
            m ^= lsb
        assert best_diff >= 1, f"HCIS averaging failed: best_diff={best_diff}"
        J |= (1 << best_v)
        U &= ~(((adj[best_v] | in_adj[best_v]) & U) | (1 << best_v))
    # Verify independence and coverage
    cov = J
    m = J
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        assert (adj[u] & J) == 0, "J not independent!"
        cov |= (adj[u] & verts_mask)
        m ^= lsb
    assert 2 * cov.bit_count() >= verts_mask.bit_count() + J.bit_count()
    return J, cov

tested_graphs = 0
tested_qks = 0
max_w_ratio = 0.0
max_subset_ratio = 0.0

for n in range(3, 10):
    for _ in range(150):
        p = random.choice([0.1, 0.25, 0.5, 0.75, 0.9])
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and random.random() < p:
                    adj[u] |= (1 << v)
        qks, in_adj = all_qks(n, adj)
        L_mask = 0
        for q, n1 in qks:
            L_mask |= q
        ell = L_mask.bit_count()
        r = max((n1 & L_mask).bit_count() for q, n1 in qks)
        tested_graphs += 1

        # 1. Check HCIS and |W(Q0)| <= 2*(r - |N^+[Q0] cap L|) for EVERY QK
        for q, n1 in qks:
            tested_qks += 1
            n_in_q = 0
            m = q
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                n_in_q |= in_adj[u]
                m ^= lsb
            W = L_mask & ~(n1 | n_in_q)
            w_sz = W.bit_count()
            n1_L = (n1 & L_mask).bit_count()
            J, cov = greedy_hcis(W, n, adj, in_adj)
            # Check Q0 U J is a QK
            qj = q | J
            n1_qj = n1 | cov
            # Recompute full N^+[qj] cap L
            full_n1_qj = qj
            m = qj
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                full_n1_qj |= adj[u]
                m ^= lsb
            assert (full_n1_qj & L_mask).bit_count() <= r
            assert w_sz <= 2 * (r - n1_L), f"W bound failed: {w_sz} > 2*({r}-{n1_L})"
            if r > n1_L:
                max_w_ratio = max(max_w_ratio, w_sz / (r - n1_L))
            # Check |N^-(Q0) cap L| >= ell - 2r + |N^+[Q0] cap L|
            n_in_L = (n_in_q & L_mask & ~n1).bit_count()
            assert n_in_L >= ell - 2 * r + n1_L

        # 2. Check subset exhaustion-unstepping for 5 random subsets S <= L
        L_verts = [u for u in range(n) if (L_mask >> u) & 1]
        for _ in range(5):
            k = random.randint(1, len(L_verts))
            S_verts = random.sample(L_verts, k)
            S_mask = 0
            for u in S_verts:
                S_mask |= (1 << u)
            r_S = max((n1 & S_mask).bit_count() for q, n1 in qks)
            e_SL = sum((adj[u] & L_mask).bit_count() for u in S_verts)
            lhs = max(k - r_S, 0) ** 3
            rhs = 6 * (r_S ** 2) * e_SL
            assert lhs <= rhs, f"Subset exhaustion failed: {lhs} > {rhs}"
            if rhs > 0:
                max_subset_ratio = max(max_subset_ratio, lhs / rhs)

print(f"Verified HCIS & |W(Q0)| <= 2(r - |N^+[Q0] cap L|) across {tested_graphs} random digraphs and {tested_qks} QKs: ALL PASSED!")
print(f"Max observed |W(Q0)| / (r - |N^+[Q0] cap L|): {max_w_ratio:.4f} (bound: 2.0000)")
print(f"Max observed (|S|-r_S)_+^3 / (6 r_S^2 e(S,L)): {max_subset_ratio:.6f} (bound: 1.0000)")
