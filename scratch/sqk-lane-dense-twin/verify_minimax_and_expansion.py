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
    return qks, in_adj

def induced_all_qks(verts_mask, n, adj):
    verts = [u for u in range(n) if (verts_mask >> u) & 1]
    k = len(verts)
    if k == 0:
        return []
    pos = {u: i for i, u in enumerate(verts)}
    sub_adj = [0] * k
    for i, u in enumerate(verts):
        m = adj[u] & verts_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            sub_adj[i] |= (1 << pos[v])
            m ^= lsb
    qks, _ = all_qks(k, sub_adj)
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
    return lifted

def closed_out(mask, adj, restrict):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= (adj[u] & restrict)
        m ^= lsb
    return res

def verify_minimax_exhaustion(n, adj):
    qks, in_adj = all_qks(n, adj)
    L_mask = 0
    for q, _ in qks:
        L_mask |= q
    ell = L_mask.bit_count()
    r = max((n1 & L_mask).bit_count() for _, n1 in qks)
    a_L = sum((adj[u] & L_mask).bit_count() for u in range(n) if (L_mask >> u) & 1)

    cur_D = (1 << n) - 1
    total_arcs = 0
    r_min_obs = 0
    all_R_union = 0

    while cur_D:
        Lambda_i = (cur_D & L_mask).bit_count()
        inner_D = cur_D
        R_list = []
        inner_arcs = 0
        while inner_D:
            sub_qks = induced_all_qks(inner_D, n, adj)
            # Pick R minimizing |N^+_{inner_D}[R] cap L| (NOT maximal!)
            best_R = None
            best_s = 10**9
            for cand in sub_qks:
                s = (closed_out(cand, adj, inner_D) & L_mask).bit_count()
                if s < best_s:
                    best_s = s
                    best_R = cand
            R = best_R
            assert (R & ~L_mask) == 0
            assert (R & all_R_union) == 0, "R_ij not disjoint!"
            all_R_union |= R
            r_min_obs = max(r_min_obs, best_s)
            lam_j = (inner_D & L_mask).bit_count()
            del_set = closed_out(R, adj, inner_D)
            next_inner = inner_D & ~del_set
            # Count vertices in next_inner cap L with an arc to R
            c_j = 0
            m = next_inner & L_mask
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                if adj[u] & R:
                    c_j += 1
                m ^= lsb
            assert c_j >= max(lam_j + best_s - 2 * r, 0), f"HCIS inner bound failed: {c_j} < {lam_j + best_s - 2*r}"
            inner_arcs += c_j
            R_list.append(R)
            inner_D = next_inner
        # Unstep R_list to Q_i (NO maximality used!)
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
        A_i = closed_out(Q_i, adj, cur_D)
        for R in R_list:
            assert (R & ~A_i) == 0
        assert (A_i & L_mask).bit_count() <= r
        if r_min_obs > 0:
            assert inner_arcs + 1e-9 >= (max(Lambda_i - 2 * r, 0) ** 2) / (2.0 * r_min_obs)
        total_arcs += inner_arcs
        cur_D &= ~A_i

    assert total_arcs <= a_L
    lhs = max(ell - 2 * r, 0) ** 3
    rhs = 6 * r * max(r_min_obs, 1) * a_L
    assert lhs <= rhs
    return r, r_min_obs

tested = 0
strict_smaller = 0
for n in range(3, 10):
    for _ in range(150):
        p = random.choice([0.15, 0.3, 0.5, 0.7])
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and random.random() < p:
                    adj[u] |= (1 << v)
        r, r_min_obs = verify_minimax_exhaustion(n, adj)
        tested += 1
        if r_min_obs < r:
            strict_smaller += 1

print(f"Verified Minimax Exhaustion-Unstepping on {tested} random digraphs (n=3..9): ALL PASSED!")
print(f"Graphs with r_min_obs < r: {strict_smaller}/{tested}")

# Check exact numeric constants of Theorem 5
assert 4 * math.log(4) - 3 > 2.5
assert 13 / 128 > 1 / 10
print(f"Theorem 5 Chernoff constant 4*ln(4)-3 = {4*math.log(4)-3:.6f} > 2.5; Bonferroni constant 13/128 = {13/128:.6f} > 0.1")
