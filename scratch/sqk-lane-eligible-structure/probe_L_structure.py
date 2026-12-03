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
    return qks

# Check 1: Can Q in Q(D) fail to be a QK of D[L(D)]?
non_qk_in_DL = 0
total_with_proper_L = 0
example_non_qk = None

for _ in range(3000):
    n = random.randint(4, 9)
    p = random.choice([0.2, 0.3, 0.4, 0.5])
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and random.random() < p:
                adj[u] |= (1 << v)
    qks = all_qks(n, adj)
    L_mask = 0
    for q, n1 in qks:
        L_mask |= q
    if L_mask == (1 << n) - 1:
        continue
    total_with_proper_L += 1
    # Check if every q in qks is a QK of D[L]
    for q, n1 in qks:
        n1_L = n1 & L_mask
        n2_L = n1_L
        m = n1_L & ~q
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            n2_L |= (adj[u] & L_mask)
            m ^= lsb
        if n2_L != L_mask:
            non_qk_in_DL += 1
            if example_non_qk is None:
                example_non_qk = (n, adj, L_mask, q)
            break

print(f"Graphs with L != V: {total_with_proper_L}, graphs where some Q in Q(D) is NOT a QK of D[L]: {non_qk_in_DL}")
if example_non_qk:
    n, adj, L_mask, q = example_non_qk
    print(f"Example: n={n}, L={bin(L_mask)}, Q={bin(q)}")

# Check 2: Simulated annealing / hill climbing to MINIMIZE r(D)/|L(D)| on n=8..13
print("\n=== Adversarial local search to minimize r(D)/|L(D)| ===")
for n in [7, 8, 9, 10, 11]:
    best_ratio = 1.0
    best_info = None
    for restart in range(25):
        # Start from random tournament or dense digraph
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if random.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        
        def eval_graph(adj):
            qks = all_qks(n, adj)
            L_mask = 0
            for q, n1 in qks:
                L_mask |= q
            ell = L_mask.bit_count()
            r = max((n1 & L_mask).bit_count() for q, n1 in qks)
            return r / ell, ell, r, len(qks)
        
        cur_ratio, cur_ell, cur_r, cur_nq = eval_graph(adj)
        for step in range(150):
            u = random.randrange(n)
            v = random.randrange(n)
            if u == v:
                continue
            # Flip arc u->v or reverse u<->v
            old_u, old_v = adj[u], adj[v]
            mode = random.randrange(3)
            if mode == 0:
                adj[u] ^= (1 << v)
            elif mode == 1:
                # reverse
                has_uv = (adj[u] >> v) & 1
                has_vu = (adj[v] >> u) & 1
                adj[u] = (adj[u] & ~(1 << v)) | (has_vu << v)
                adj[v] = (adj[v] & ~(1 << u)) | (has_uv << u)
            else:
                # make oriented u->v
                adj[u] |= (1 << v)
                adj[v] &= ~(1 << u)
            nr, nell, n_r, nnq = eval_graph(adj)
            if nr <= cur_ratio:
                cur_ratio, cur_ell, cur_r, cur_nq = nr, nell, n_r, nnq
            else:
                adj[u], adj[v] = old_u, old_v
        if cur_ratio < best_ratio:
            best_ratio = cur_ratio
            best_info = (cur_ell, cur_r, cur_nq, list(adj))
    ell, r, nq, adj = best_info
    # Check if it's a tournament on L
    L_mask = 0
    for q, _ in all_qks(n, adj):
        L_mask |= q
    L_verts = [i for i in range(n) if (L_mask >> i) & 1]
    edges_in_L = sum((adj[u] & L_mask).bit_count() for u in L_verts)
    max_pairs = ell * (ell - 1) // 2
    print(f"n={n:2d}: min r/|L| = {best_ratio:.4f} (r={r}, |L|={ell}, #QKs={nq}, arcs_in_L={edges_in_L}/{max_pairs})")
