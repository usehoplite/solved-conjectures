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
    return qks

def induced_qks(verts_mask, n, adj):
    """Find all inclusion-maximal QKs of D[verts_mask]."""
    verts = [u for u in range(n) if (verts_mask >> u) & 1]
    k = len(verts)
    if k == 0:
        return []
    # Map to 0..k-1
    pos = {u: i for i, u in enumerate(verts)}
    sub_adj = [0] * k
    for i, u in enumerate(verts):
        m = adj[u] & verts_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            sub_adj[i] |= (1 << pos[v])
            m ^= lsb
    qks = all_qks(k, sub_adj)
    # Lift masks back to original vertex indices
    lifted = []
    for q, n1 in qks:
        oq = 0
        m = q
        while m:
            lsb = m & -m
            i = lsb.bit_length() - 1
            oq |= (1 << verts[i])
            m ^= lsb
        lifted.append(oq)
    # Keep inclusion-maximal
    max_qks = []
    for q in lifted:
        if not any((q != q2) and ((q & q2) == q) for q2 in lifted):
            max_qks.append(q)
    return max_qks

def closed_out(mask, n, adj, restrict):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= (adj[u] & restrict)
        m ^= lsb
    return res

def run_exhaustion_proof_check(n, adj):
    qks = all_qks(n, adj)
    L_mask = 0
    for q, n1 in qks:
        L_mask |= q
    ell = L_mask.bit_count()
    r = max((n1 & L_mask).bit_count() for q, n1 in qks)
    a_L = sum((adj[u] & L_mask).bit_count() for u in range(n) if (L_mask >> u) & 1)
    
    # Verify our exhaustion algorithm step by step
    cur_D = (1 << n) - 1
    total_counted_arcs = 0
    sum_quad = 0.0
    
    while cur_D:
        Lambda_i = (cur_D & L_mask).bit_count()
        # Inner loop to exhaustion
        inner_D = cur_D
        R_list = []
        inner_arcs = 0
        while inner_D:
            max_qks = induced_qks(inner_D, n, adj)
            R = max_qks[0]
            assert (R & ~L_mask) == 0, "R not subset of L!"
            del_set = closed_out(R, n, adj, inner_D)
            assert (del_set & L_mask).bit_count() <= r, "del_set exceeds r!"
            next_inner = inner_D & ~del_set
            # Count vertices in L cap next_inner (each has arc to R)
            rem_L = (next_inner & L_mask).bit_count()
            # Verify every vertex in L cap next_inner has an arc to R
            m = next_inner & L_mask
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                assert (adj[u] & R) != 0, "Maximality failed!"
                m ^= lsb
            inner_arcs += rem_L
            R_list.append(R)
            inner_D = next_inner
        # Unstep R_list to Q_i
        Q_i = R_list[-1]
        for R in reversed(R_list[:-1]):
            n_out_Q = 0
            m = Q_i
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                n_out_Q |= adj[u]
                m ^= lsb
            Q_i = Q_i | (R & ~n_out_Q)
        # Verify union R_list <= N^+_{cur_D}[Q_i]
        A_i = closed_out(Q_i, n, adj, cur_D)
        for R in R_list:
            assert (R & ~A_i) == 0, "Unstepping failed to cover R!"
        assert (A_i & L_mask).bit_count() <= r, "A_i exceeds r!"
        
        # Check inner bound: inner_arcs >= Lambda_i * max(Lambda_i - r, 0) / (2 * r)
        lb_i = Lambda_i * max(Lambda_i - r, 0) / (2.0 * r)
        assert inner_arcs + 1e-9 >= lb_i, f"Inner bound failed: {inner_arcs} < {lb_i}"
        total_counted_arcs += inner_arcs
        sum_quad += lb_i
        cur_D = cur_D & ~A_i
    
    assert total_counted_arcs <= a_L, f"Counted arcs {total_counted_arcs} > a_L {a_L}"
    lhs = max(ell - r, 0) ** 3
    rhs = 6 * (r ** 2) * a_L
    assert lhs <= rhs, f"Main inequality failed: {lhs} > {rhs}"
    bound = ell / ((6 * ell) ** (1/3) + 1)
    assert r + 1e-9 >= bound, f"r bound failed: {r} < {bound}"
    return ell, r, a_L, total_counted_arcs, lhs / rhs if rhs > 0 else 0.0

max_tightness = 0.0
tested = 0
for n in range(3, 10):
    for _ in range(150):
        p = random.choice([0.15, 0.3, 0.5, 0.7])
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and random.random() < p:
                    adj[u] |= (1 << v)
        ell, r, a_L, cnt, tight = run_exhaustion_proof_check(n, adj)
        tested += 1
        if tight > max_tightness:
            max_tightness = tight

print(f"Verified sharpened Spiro Lemma 4.1 on {tested} random digraphs (n=3..9): ALL PASSED!")
print(f"Max (ell - r)^3 / (6 r^2 a_L) observed: {max_tightness:.6f}")

# Also test the 4-vertex example s -> x -> u -> y where u not in L has no in-neighbor in L
adj4 = [1 << 1, 1 << 2, 1 << 3, 0]
qks4 = all_qks(4, adj4)
L4 = 0
for q, _ in qks4:
    L4 |= q
print(f"4-vertex path 0->1->2->3: QKs={[bin(q) for q, _ in qks4]}, L={bin(L4)} (vertex 2 has only in-neighbor 1 not in L)")
