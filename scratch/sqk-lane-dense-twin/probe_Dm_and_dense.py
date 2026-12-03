import random

def build_Dm(m, mode="random", seed=42):
    """
    Build D_m on n = m^3 vertices: clusters C_{i,j} of size m for (i,j) in [m]^2.
    All vertices in C_{i,j} have the same out-neighborhood S_{i,j}, picking 1 vertex
    from each other cluster C_{i',j'}.
    """
    rng = random.Random(seed)
    M = m * m
    n = m * m * m
    # For each target cluster c2 in [M], assign a balanced map f(., c2) : [M]\{c2} -> [m]
    f = [[0] * M for _ in range(M)]
    for c2 in range(M):
        if mode == "random":
            # Balanced: each k in [m] appears ~m times
            vals = [k for k in range(m) for _ in range(m)]
            vals.pop()  # M-1 entries
            rng.shuffle(vals)
            idx = 0
            for c1 in range(M):
                if c1 == c2:
                    continue
                f[c1][c2] = vals[idx]
                idx += 1
        elif mode == "algebraic":
            # f((i,j), (i',j')) = (i*i' + j*j' + i + j') % m
            i2, j2 = divmod(c2, m)
            for c1 in range(M):
                if c1 == c2:
                    continue
                i1, j1 = divmod(c1, m)
                f[c1][c2] = (i1 * i2 + j1 * j2 + i1 + j2) % m
        elif mode == "row_only":
            # Depends only on i1 (so clusters in same row i1 are out-twins!)
            i2, j2 = divmod(c2, m)
            for c1 in range(M):
                if c1 == c2:
                    continue
                i1, j1 = divmod(c1, m)
                f[c1][c2] = (i1 + i2 + j2) % m
    adj = [0] * n
    in_adj = [0] * n
    for c1 in range(M):
        out_mask = 0
        for c2 in range(M):
            if c2 == c1:
                continue
            v = c2 * m + f[c1][c2]
            out_mask |= (1 << v)
        for k in range(m):
            u = c1 * m + k
            adj[u] = out_mask
    for u in range(n):
        m_out = adj[u]
        while m_out:
            lsb = m_out & -m_out
            v = lsb.bit_length() - 1
            in_adj[v] |= (1 << u)
            m_out ^= lsb
    return n, adj, in_adj

def closed_out(mask, adj):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= adj[u]
        m ^= lsb
    return res

def is_qk(mask, n, adj):
    full = (1 << n) - 1
    n1 = closed_out(mask, adj)
    if n1 == full:
        return True, n1
    n2 = closed_out(n1, adj)
    return (n2 == full), n1

def cl_qk(sub_mask, n, adj, in_adj):
    """Find a QK of D[sub_mask] via standard Chvatal-Lovasz recursion."""
    if sub_mask == 0:
        return 0
    # Pick a vertex (e.g. lowest bit)
    lsb = sub_mask & -sub_mask
    v = lsb.bit_length() - 1
    rem = sub_mask & ~(lsb | (adj[v] & sub_mask))
    q = cl_qk(rem, n, adj, in_adj)
    # Check if v has an in-neighbor in q (impossible since q in rem? Wait: q in D - N^+[v], so v has no out-neighbor in q,
    # v could have an in-neighbor in q!)
    if (in_adj[v] & q) == 0:
        # Also v has no out-neighbor in q because q <= rem = sub_mask \ N^+[v]
        return q | lsb
    return q

def random_mis_unstep(n, adj, in_adj, rng):
    """Pick a random maximal independent set J, then unstep if not already QK."""
    order = list(range(n))
    rng.shuffle(order)
    J = 0
    forb = 0
    for u in order:
        if not ((forb >> u) & 1):
            J |= (1 << u)
            forb |= (1 << u) | adj[u] | in_adj[u]
    ok, n1 = is_qk(J, n, adj)
    if ok:
        return J, n1, True
    # Unstep from D - N^+[J]
    full = (1 << n) - 1
    rem = full & ~n1
    Qp = cl_qk(rem, n, adj, in_adj)
    # Q = Qp U (J \ N^+(Qp))
    n_out_Qp = closed_out(Qp, adj) & ~Qp
    Q = Qp | (J & ~n_out_Qp)
    ok2, n1_Q = is_qk(Q, n, adj)
    assert ok2
    return Q, n1_Q, False

for m in [2, 3, 4, 5]:
    for mode in ["random", "algebraic", "row_only"]:
        n, adj, in_adj = build_Dm(m, mode=mode)
        # Check how many clusters C_{i,j} are QKs
        qk_clusters = 0
        for c in range(m * m):
            cmask = ((1 << m) - 1) << (c * m)
            ok, n1 = is_qk(cmask, n, adj)
            if ok:
                qk_clusters += 1
        rng = random.Random(123)
        best_cov = 0
        direct_qks = 0
        trials = 40
        for _ in range(trials):
            Q, n1, direct = random_mis_unstep(n, adj, in_adj, rng)
            if direct:
                direct_qks += 1
            best_cov = max(best_cov, n1.bit_count())
        print(f"D_{m} ({mode:9s}): n={n:3d}, cluster_QKs={qk_clusters:2d}/{m*m:2d} (cov={m*m+m-1:2d}), "
              f"direct_MIS_QKs={direct_qks:2d}/{trials}, max|N^+[Q]|={best_cov:3d} ({best_cov/n:.3f}n)")
