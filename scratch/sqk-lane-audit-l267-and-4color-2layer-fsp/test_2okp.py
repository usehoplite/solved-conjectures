import random

def find_out_kernel_bipartite(n, adj, mask, partA):
    """Richardson's algorithm on induced bipartite subdigraph D[mask] with bipartition (mask & partA, mask & ~partA)."""
    # Actually, since n is small, we can do exact out-kernel search or Richardson
    verts = [v for v in range(n) if (mask >> v) & 1]
    if not verts:
        return 0
    # Use exact backtracking (very fast for n <= 16)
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
            if cov == mask:
                return chosen
            return None
        v = verts[idx]
        # try including v first if allowed
        if not ((forb >> v) & 1):
            res = bt(idx + 1, chosen | (1 << v), forb | (adj[v] & mask) | in_sub[v])
            if res is not None:
                return res
        return bt(idx + 1, chosen, forb)
    return bt(0, 0, 0)

def n_plus(n, adj, mask):
    res = 0
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        res |= adj[u]
        m ^= lb
    return res

def two_okp_strong_p(n, adj, B1, B2):
    """Run Cross-In-Cover + Block-Swap on V = B1 u B2 (both OKP)."""
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    U, T = B1, B2
    # Cross-In-Cover initialization: move u in U with N^-(u) cap T == 0 to T
    changed = True
    while changed:
        changed = False
        m = U
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            m ^= lb
            if (in_adj[u] & T) == 0:
                U ^= (1 << u)
                T |= (1 << u)
                changed = True
    if U == 0:
        # D = D[T] is OKP -> out-kernel K, then Theorem A
        K = find_out_kernel_bipartite(n, adj, full, 0)
        assert K is not None
        # Theorem A: Q0 = K, Q1 = out-kernel of V \ K? Wait: Q1 = {k(v)}? No, K is out-kernel of D!
        # Wait: if D has out-kernel K, does V \ K have an out-kernel? Here D is OKP so V \ K DOES!
        Q1 = find_out_kernel_bipartite(n, adj, full ^ K, 0)
        assert Q1 is not None
        return K, Q1, 0
    moved_U_to_T = 0
    steps = 0
    while True:
        K2 = find_out_kernel_bipartite(n, adj, T, 0)
        assert K2 is not None, "T lost OKP!"
        X = T & ~n_plus(n, adj, U)
        # src(D[X])
        srcX = 0
        m = X
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            if (in_adj[v] & X) == 0:
                srcX |= (1 << v)
        P = K2 & srcX
        if P == 0:
            W = U | (X & ~K2)
            Q0 = find_out_kernel_bipartite(n, adj, W, 0)
            assert Q0 is not None, "W lost OKP!"
            return Q0, K2, steps
        assert (P & moved_U_to_T) == 0, f"VIOLATION U->T->U at step {steps}: P={P}, moved={moved_U_to_T}"
        # Push set S
        T_rem = T & ~P
        S = 0
        m = U
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            m ^= lb
            if (in_adj[u] & T_rem) == 0:
                S |= (1 << u)
        moved_U_to_T |= S
        U = (U & ~S) | P
        T = T_rem | S
        steps += 1
        assert steps <= n + 2, "Too many steps!"

def verify_strong_p(n, adj, Q0, Q1):
    full = (1 << n) - 1
    for Q in (Q0, Q1):
        # independent
        assert (Q & n_plus(n, adj, Q)) == 0
        # 2-cover
        c1 = Q | n_plus(n, adj, Q)
        c2 = c1 | n_plus(n, adj, c1)
        assert c2 == full
    c1_0 = Q0 | n_plus(n, adj, Q0)
    c1_1 = Q1 | n_plus(n, adj, Q1)
    assert (c1_0 | c1_1) == full
    assert Q0.bit_count() + Q1.bit_count() <= n
    assert (Q0 & Q1) == 0

def main():
    # Test the 7-vertex trace: v=0, a=1, p=2, u=3, k=4, w=5, b=6
    # U0 = {0, 1}, T0 = {2, 3, 4, 5, 6}
    # Arcs: p->v (2->0), u->p (3->2), k->p (4->2), w->k (5->4), w->u (5->3), a->w (1->5), b->a (6->1)
    # Add SF arcs: b->w? no, need in-neighbors for w(1->5), b(e.g. 0->6 or 2->6? 2->6 ok)
    # Wait: if 0->6, then b not in X0. Need in-neighbor for 2(u,k), 3(w), 4(w), 5(a), 6(v or p), 0(p), 1(b).
    adj = [0] * 7
    edges = [(2, 0), (3, 2), (4, 2), (5, 4), (5, 3), (1, 5), (6, 1), (0, 6)]
    for x, y in edges:
        adj[x] |= (1 << y)
    Q0, Q1, steps = two_okp_strong_p(7, adj, (1 << 0) | (1 << 1), ((1 << 7) - 1) ^ ((1 << 0) | (1 << 1)))
    verify_strong_p(7, adj, Q0, Q1)
    print(f"7-vertex trace PASS in {steps} steps: Q0={Q0}, Q1={Q1}")

    # Test 300 diverse 4-colorable SF digraphs (oriented, digons, sinks, disconnected)
    rng = random.Random(270)
    max_steps = 0
    for trial in range(300):
        n = rng.randint(4, 14)
        colors = [rng.randint(0, 3) for _ in range(n)]
        adj = [0] * n
        p_arc = rng.uniform(0.15, 0.9)
        mode = trial % 4  # 0: oriented, 1: digons, 2: disconnected, 3: with sinks
        if mode == 2 and n >= 8:
            # two disconnected 4-colorable components
            split = n // 2
            pairs = [(u, v) for u in range(split) for v in range(u+1, split)] + \
                    [(u, v) for u in range(split, n) for v in range(u+1, n)]
        else:
            pairs = [(u, v) for u in range(n) for v in range(u+1, n)]
        sinks = {n - 1} if mode == 3 else set()
        for u, v in pairs:
            if colors[u] == colors[v]:
                continue
            if mode == 0:
                if rng.random() < p_arc:
                    if rng.random() < 0.5:
                        adj[u] |= (1 << v)
                    else:
                        adj[v] |= (1 << u)
            else:
                if u not in sinks and rng.random() < p_arc:
                    adj[u] |= (1 << v)
                if v not in sinks and rng.random() < p_arc:
                    adj[v] |= (1 << u)
        # ensure SF
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                cands = [u for u in range(n) if u != v and colors[u] != colors[v] and u not in sinks]
                if mode == 2 and n >= 8:
                    cands = [u for u in cands if (u < n // 2) == (v < n // 2)]
                if not cands:
                    # change color of one vertex to allow an arc
                    cands = [u for u in range(n) if u != v and u not in sinks]
                    u = rng.choice(cands)
                    colors[u] = (colors[v] + 1) % 4
                    # clear same-color arcs of u
                    for w in range(n):
                        if colors[w] == colors[u]:
                            adj[u] &= ~(1 << w)
                            adj[w] &= ~(1 << u)
                    adj[u] |= (1 << v)
                else:
                    adj[rng.choice(cands)] |= (1 << v)
        B1 = sum((1 << v) for v in range(n) if colors[v] in (0, 1))
        B2 = sum((1 << v) for v in range(n) if colors[v] in (2, 3))
        Q0, Q1, st = two_okp_strong_p(n, adj, B1, B2)
        verify_strong_p(n, adj, Q0, Q1)
        max_steps = max(max_steps, st)
    print(f"300/300 diverse 4-colorable SF digraphs PASS (max Block-Swap steps = {max_steps})")

if __name__ == "__main__":
    main()
