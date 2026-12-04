def check_d_sink(r, s):
    # 0 = t
    # 1 = a
    # 2, 3, 4 = b1, b2, b3 (C3)
    # 5 .. 5+r-1 = A_1..A_r (sinks from 1)
    # 5+r .. 5+r+3s-1 = B_{i,j} (sinks from 2,3,4)
    n = 5 + r + 3 * s
    out = [0] * n
    def add(u, v):
        out[u] |= (1 << v)
    add(0, 1)
    for b in [2, 3, 4]:
        add(1, b)
        add(b, 0)
    add(2, 3); add(3, 4); add(4, 2)
    for j in range(r):
        add(1, 5 + j)
    for i, b in enumerate([2, 3, 4]):
        for j in range(s):
            add(b, 5 + r + i * s + j)

    # Verify source-free and oriented (no digons)
    in_m = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                in_m[v] |= (1 << u)
                assert not ((out[v] >> u) & 1), "digon!"
    assert all(in_m[v] != 0 for v in range(n)), "not source-free!"

    # Exact enumeration of ALL V1D-QKs at t=0!
    # Since leaves 5..n-1 have out-degree 0, a vertex v in 5..n-1 is 2-dominated by Q
    # iff v in Q OR its unique in-neighbor is in N^+[Q]!
    # So we just enumerate all independent sets Q_core subseteq {0,1,2,3,4} that intersect N^-[0]={0,2,3,4}
    # and 2-dominate {0,1,2,3,4} (note leaves have no out-arcs so they never help dominate core!).
    core_in_t = (1 << 0) | (1 << 2) | (1 << 3) | (1 << 4)
    min_size = n + 1
    best_qs = []
    for mask in range(1, 32):
        if not (mask & core_in_t):
            continue
        # check independent in core
        indep = True
        for u in range(5):
            if (mask >> u) & 1:
                if out[u] & mask:
                    indep = False
                    break
        if not indep:
            continue
        # compute 1-dom and 2-dom of mask
        d1 = 0
        for u in range(5):
            if (mask >> u) & 1:
                d1 |= out[u]
        d2 = 0
        for u in range(n):
            if (d1 >> u) & 1:
                d2 |= out[u]
        reach2 = mask | d1 | d2
        # core {0..4} must be 2-dominated by mask (leaves can't help)
        if (reach2 & 31) != 31:
            continue
        # Every leaf NOT in reach2 MUST be added to Q!
        # Can we add those leaves? Only if they are NOT adjacent to mask!
        # (A leaf v has unique in-neighbor u; if u in mask then v in d1 <= reach2, so v not in reach2 => u not in mask => v is non-adjacent to mask!)
        uncovered_leaves = ((1 << n) - 1) & ~reach2
        assert (uncovered_leaves & 31) == 0
        full_q = mask | uncovered_leaves
        # double check full_q is a valid V1D-QK of D!
        sz = full_q.bit_count()
        if sz < min_size:
            min_size = sz
            best_qs = [full_q]
        elif sz == min_size:
            best_qs.append(full_q)
    print(f"D_sink(r={r}, s={s}): n={n}, floor(n/2)={n//2}, min V1D-QK at t=0 = {min_size} (CE={min_size > n//2}), num_min={len(best_qs)}")
    return min_size > n // 2

for r, s in [(2, 1), (4, 2), (6, 3), (8, 4), (10, 5), (12, 6)]:
    check_d_sink(r, s)

# ALSO CHECK: Is D_sink(8, 4) a counterexample to Strict Even-Order SQK at n+1 = 26?!
# Wait: Lane 57's theorem says: V1D-SQK(n-1) => Strict Even-Order SQK(n)!
# Does a V1D-SQK counterexample at n=25 give a non-cycle-union tight even-order digraph at n=26?!
# NO! Wait: if we add a new sink x with N^-(x) = {0} (so t=0 is the unique in-neighbor of x!),
# then ANY QK Q of D+x that avoids x MUST 2-dominate x, which means Q MUST 1-dominate t=0!
# Wait: if Q DOES contain x, then Q cannot contain 0, and Q \ {x} is a QK of D... wait: Q \ {x} could be {1} (size 1!!), so {1, x} has size 2!
# So adding ONE sink doesn't force gamma_QK = n/2; it's V1D-SQK itself that is refuted!
