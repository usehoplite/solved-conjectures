import itertools

def has_out_kernel(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    if not verts:
        return True
    in_sub = [0] * n
    for u in verts:
        for v in verts:
            if (adj[u] >> v) & 1:
                in_sub[v] |= (1 << u)
    def bt(idx, chosen, forb):
        if idx == len(verts):
            cov = chosen
            m = chosen
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                cov |= (adj[u] & mask)
                m ^= lb
            return cov == mask
        v = verts[idx]
        if not ((forb >> v) & 1):
            if bt(idx + 1, chosen | (1 << v), forb | (adj[v] & mask) | in_sub[v]):
                return True
        return bt(idx + 1, chosen, forb)
    return bt(0, 0, 0)

def is_okp(n, adj, mask):
    # check all nonempty subsets of mask have an out-kernel
    sub = mask
    while sub:
        if not has_out_kernel(n, adj, sub):
            return False
        sub = (sub - 1) & mask
    return True

def is_c3_oriented(adj, verts):
    a, b, c = verts
    # must be oriented 3-cycle: either a->b->c->a or a->c->b->a, no other arcs
    def edge(u, v): return (adj[u] >> v) & 1
    e = (edge(a,b), edge(b,a), edge(b,c), edge(c,b), edge(c,a), edge(a,c))
    return e in ((1,0,1,0,1,0), (0,1,0,1,0,1))

def check_all_5v(allow_digons=False):
    # Pairs among 5 vertices: 10 pairs.
    # If oriented: 3 states per pair (0: none, 1: u->v, 2: v->u) -> 3^10 = 59,049
    # If digons: 4 states per pair -> 4^10 = 1,048,576 (fast if we filter!)
    pairs = [(u, v) for u in range(5) for v in range(u+1, 5)]
    full = 31
    total = 0
    ok_free = 0
    survive_a = 0
    survive_ab = 0
    surviving_non_k5 = []
    surviving_k5_scores = set()
    states = range(4) if allow_digons else range(3)
    # For speed, notice: if H is NOT K_5, it has a non-edge; by symmetry we can just enumerate all 3^10 = 59,049 oriented!
    # For digons, we only need to check chi(H) >= 4 (so H contains K_4)!
    if not allow_digons:
        for cfg in itertools.product(states, repeat=10):
            total += 1
            adj = [0] * 5
            deg_undir = [0] * 5
            non_edges = []
            for (u, v), st in zip(pairs, cfg):
                if st == 1:
                    adj[u] |= (1 << v); deg_undir[u] += 1; deg_undir[v] += 1
                elif st == 2:
                    adj[v] |= (1 << u); deg_undir[u] += 1; deg_undir[v] += 1
                else:
                    non_edges.append((u, v))
            # Quick filter: must be OK-free -> no vertex of out-degree 4
            if any(adj[u].bit_count() == 4 for u in range(5)):
                continue
            if has_out_kernel(5, adj, full):
                continue
            ok_free += 1
            # Check if exists a in 0..4 such that H - a is OKP
            if any(is_okp(5, adj, full ^ (1 << a)) for a in range(5)):
                continue
            survive_a += 1
            # Check if exists non-edge (u,v) such that H - {u,v} is OKP (i.e. not oriented C_3)
            if any(not is_c3_oriented(adj, [w for w in range(5) if w != u and w != v]) for (u, v) in non_edges):
                continue
            survive_ab += 1
            if non_edges:
                surviving_non_k5.append((adj, non_edges))
            else:
                scores = tuple(sorted(adj[u].bit_count() for u in range(5)))
                surviving_k5_scores.add(scores)
        print(f"Oriented 5v: total={total}, OK-free={ok_free}, no-OKP-(H-a)={survive_a}, no-OKP-(H-{{a,b}})={survive_ab}")
        print(f"  Surviving non-K5: {len(surviving_non_k5)}")
        print(f"  Surviving K5 score sequences: {sorted(surviving_k5_scores)}")
    else:
        # With digons: H must have chi(H) >= 4 -> H contains K_4!
        # WLOG {0,1,2,3} is K_4 (6 pairs, each in {1,2,3}: 3^6 = 729).
        # Vertex 4 has 4 pairs to {0,1,2,3} (each in {0,1,2,3}: 4^4 = 256). Total = 729 * 256 = 186,624!
        k4_pairs = [(u, v) for u in range(4) for v in range(u+1, 4)]
        v4_pairs = [(u, 4) for u in range(4)]
        for cfg1 in itertools.product((1, 2, 3), repeat=6):
            adj1 = [0] * 5
            for (u, v), st in zip(k4_pairs, cfg1):
                if st & 1: adj1[u] |= (1 << v)
                if st & 2: adj1[v] |= (1 << u)
            # Check if H - 4 (which is {0,1,2,3}) is OKP! If {0,1,2,3} is OKP, skip immediately!
            if is_okp(5, adj1, 15):
                continue
            for cfg2 in itertools.product((0, 1, 2, 3), repeat=4):
                total += 1
                adj = adj1[:]
                non_edges = []
                for (u, v), st in zip(v4_pairs, cfg2):
                    if st == 0:
                        non_edges.append((u, v))
                    else:
                        if st & 1: adj[u] |= (1 << v)
                        if st & 2: adj[v] |= (1 << u)
                if any(adj[u].bit_count() == 4 for u in range(5)):
                    continue
                if has_out_kernel(5, adj, full):
                    continue
                ok_free += 1
                if any(is_okp(5, adj, full ^ (1 << a)) for a in range(5)):
                    continue
                survive_a += 1
                if any(not is_c3_oriented(adj, [w for w in range(5) if w != u and w != v]) for (u, v) in non_edges):
                    continue
                survive_ab += 1
                if non_edges:
                    surviving_non_k5.append((adj, non_edges))
                else:
                    scores = tuple(sorted(adj[u].bit_count() for u in range(5)))
                    surviving_k5_scores.add(scores)
        print(f"Digon-allowed K4-containing 5v: checked={total}, OK-free={ok_free}, no-OKP-(H-a)={survive_a}, no-OKP-(H-{{a,b}})={survive_ab}")
        print(f"  Surviving non-K5: {len(surviving_non_k5)}")
        print(f"  Surviving K5 score sequences: {sorted(surviving_k5_scores)}")
        if surviving_non_k5:
            print("  Sample non-K5:", surviving_non_k5[0])

if __name__ == "__main__":
    check_all_5v(allow_digons=False)
    check_all_5v(allow_digons=True)
