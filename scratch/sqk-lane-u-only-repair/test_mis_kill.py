import random

def build_D_MIS_kill(d, m, k, seed=42):
    """
    Exact d-regular oriented digraph D_MIS_kill^(k)(d, m).
    Requires: m | (d - 1), 2 <= m <= d // 2, k * ((d - 1) // m) < d,
              y = d * m > 2 * (d - k * ((d - 1) // m)).
    Blocks:
      Y: size y = d * m
      For j in 0..k-1:
        A_j: independent, size d
        M_j: independent, size m
        S_j: independent, size d - m
        C_j: independent, size d
    Total n = d*m + 3*k*d.
    """
    assert (d - 1) % m == 0, f"Need m | (d-1), got m={m}, d-1={d-1}"
    assert 2 <= m <= d // 2
    r = (d - 1) // m  # external in-deg and out-deg of each y in Y per copy
    assert k * r < d
    y = d * m
    d_Y = d - k * r
    assert y > 2 * d_Y

    rng = random.Random(seed)
    Y = list(range(0, y))
    cur = y
    copies = []
    for j in range(k):
        A = list(range(cur, cur + d)); cur += d
        M = list(range(cur, cur + m)); cur += m
        S = list(range(cur, cur + d - m)); cur += (d - m)
        C = list(range(cur, cur + d)); cur += d
        copies.append((A, M, S, C))
    n = cur

    adj = [set() for _ in range(n)]
    def add_arc(u, v):
        assert u != v
        assert u not in adj[v]
        assert v not in adj[u]
        adj[u].add(v)

    # 1. Internal arcs in Y: d_Y-regular oriented circulant
    half_y = (y - 1) // 2
    offsets = rng.sample(range(1, half_y + 1), d_Y)
    for off in offsets:
        sign = rng.choice([1, -1])
        step = (sign * off) % y
        for idx in range(y):
            add_arc(Y[idx], Y[(idx + step) % y])

    # 2. For each copy j:
    for j, (A, M, S, C) in enumerate(copies):
        # 2a. A -> M complete (d x m)
        for a in A:
            for v in M:
                add_arc(a, v)
        # 2b. A -> S complete (d x (d - m))
        for a in A:
            for s in S:
                add_arc(a, s)
        # 2c. C -> A complete (d x d)
        for c in C:
            for a in A:
                add_arc(c, a)
        # 2d. M -> Y: partition Y into m slices of size d
        perm_Y_M = list(Y)
        rng.shuffle(perm_Y_M)
        for i, v in enumerate(M):
            for u in perm_Y_M[i * d : (i + 1) * d]:
                add_arc(v, u)
        # 2e. S -> C: each c in C gets 1 in-arc from S (distributed evenly across S)
        s_to_c_cnt = [0] * (d - m)
        for i, c in enumerate(C):
            s_idx = i % (d - m)
            add_arc(S[s_idx], c)
            s_to_c_cnt[s_idx] += 1
        # 2f. S -> Y: remaining (d - s_to_c_cnt[s_idx]) out-arcs of S[s_idx] go to Y,
        # so that each y in Y gets EXACTLY (r - 1) in-arcs from S!
        # Check sum: sum_s (d - s_to_c_cnt[s]) = d*(d-m) - d = d*(d - m - 1) = d*m*(r - 1) = y*(r - 1)!
        # WAIT: r = (d-1)/m => y*(r-1) = d*m*((d-1)/m - 1) = d*(d - 1 - m). EXACT MATCH!
        assert sum(d - x for x in s_to_c_cnt) == y * (r - 1)
        # Build Y_slots: (r - 1) copies of Y, avoiding multi-arcs from any s in S.
        # Round-robin on a random permutation of Y works as long as max out-deg of s <= y (d <= d*m, always true!).
        perm_Y_S = list(Y)
        rng.shuffle(perm_Y_S)
        pos = 0
        for s_idx, s in enumerate(S):
            need = d - s_to_c_cnt[s_idx]
            for _ in range(need):
                add_arc(s, perm_Y_S[pos % y])
                pos += 1
        assert pos == y * (r - 1)

        # 2g. Y -> C: each y in Y sends r out-arcs to C, each c in C gets d - 1 in-arcs from Y!
        # Check sum: y * r = d * m * ((d - 1) / m) = d * (d - 1). EXACT MATCH!
        # Round-robin over a random permutation of C: since r <= d - 1 < d = |C|, no multi-arcs!
        perm_C = list(C)
        rng.shuffle(perm_C)
        pos = 0
        for yv in Y:
            for _ in range(r):
                add_arc(yv, perm_C[pos % d])
                pos += 1
        assert pos == d * (d - 1)

    # Verify exact d-regularity and oriented
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        assert len(adj[u]) == d, f"out-deg({u})={len(adj[u])} != {d}"
        for v in adj[u]:
            assert u != v and u not in adj[v]
            in_adj[v].add(u)
    for v in range(n):
        assert len(in_adj[v]) == d, f"in-deg({v})={len(in_adj[v])} != {d}"

    return n, adj, in_adj, Y, copies


def n_plus_closed(adj, S):
    res = set(S)
    for u in S:
        res.update(adj[u])
    return res

def n_pp_closed(adj, S):
    return n_plus_closed(adj, n_plus_closed(adj, S))

def is_independent(adj, S):
    S_set = set(S)
    return all(not (adj[u] & S_set) for u in S_set)

def is_valid_qk(n, adj, Q):
    return is_independent(adj, Q) and len(n_pp_closed(adj, Q)) == n

def chvatal_lovasz_qk(adj, sub_nodes, rng):
    sub = set(sub_nodes)
    if not sub:
        return set()
    v = rng.choice(list(sub))
    rem = sub - {v} - (adj[v] & sub)
    Q_rem = chvatal_lovasz_qk(adj, rem, rng)
    for q in Q_rem:
        if v in adj[q]:
            return Q_rem
    return Q_rem | {v}

def sample_random_is(n, adj, in_adj, p, rng):
    S = [v for v in range(n) if rng.random() < p]
    rng.shuffle(S)
    I = set()
    for v in S:
        if not (adj[v] & I) and not (in_adj[v] & I):
            I.add(v)
    return I

def sample_random_mis(n, adj, in_adj, rng):
    order = list(range(n))
    rng.shuffle(order)
    I = set()
    for v in order:
        if not (adj[v] & I) and not (in_adj[v] & I):
            I.add(v)
    return I

def iterated_u_only_repair(n, adj, I0, rng, max_steps=30):
    I = set(I0)
    for step in range(max_steps):
        U = set(range(n)) - n_pp_closed(adj, I)
        if not U:
            return True, step, I
        Q_U = chvatal_lovasz_qk(adj, U, rng)
        killed = set()
        for q in Q_U:
            killed.update(adj[q] & I)
        I = (I - killed) | Q_U
        assert is_independent(adj, I)
    return False, max_steps, I

def test_theorem1(n, adj, in_adj, K):
    R = set(range(n))
    T = set()
    rounds = 0
    while True:
        to_peel = []
        for v in range(n):
            if v in T:
                continue
            n1 = in_adj[v] | {v}
            n2 = set(n1)
            for u in n1:
                n2.update(in_adj[u])
            if len(n2 & R) < K:
                to_peel.append(v)
        if not to_peel:
            break
        rounds += 1
        for v in to_peel:
            T.add(v)
            R.discard(v)
            R -= adj[v]
    return rounds, len(T), len(R)

if __name__ == "__main__":
    # Choose m | (d-1) with d ~ m^2 => n = d*m + 3*k*d ~ m^3, d ~ n^(2/3)!
    for (d, m, k) in [(25, 6, 2), (49, 8, 3), (65, 8, 4), (82, 9, 4), (101, 10, 5)]:
        n, adj, in_adj, Y, copies = build_D_MIS_kill(d, m, k, seed=42)
        print(f"\n=== D_MIS_kill^(k={k})(d={d}, m={m}): n={n}, |Y|={len(Y)}, d/n^(2/3)={d/(n**(2/3)):.3f}, 2kd/n={2*k*d/n:.3f} ===")

        # Check Q* = union A_j is a valid QK of D
        Q_star = set()
        for (A, M, S, C) in copies:
            Q_star.update(A)
        assert is_valid_qk(n, adj, Q_star)
        print(f"  Q* = U A_j: valid QK, |N^+[Q*]| = {len(n_plus_closed(adj, Q_star))} = {len(n_plus_closed(adj, Q_star))/d:.2f}*d ({len(n_plus_closed(adj, Q_star))/n:.3f}n)")

        # Theorem 1 check (K = 4*d)
        rounds, t_sz, r_sz = test_theorem1(n, adj, in_adj, K=4*d)
        print(f"  Theorem 1 (K=4d): rounds={rounds}, |T*|={t_sz}, |R*|={r_sz}")

        rng = random.Random(123)
        for mode, p in [("p=0.5/d", 0.5/d), ("p=1.0/d", 1.0/d), ("p=2.0/d", 2.0/d), ("MIS", None)]:
            covs = []
            steps_list = []
            collapsed = 0
            cycled = 0
            trials = 40
            for t in range(trials):
                I0 = sample_random_mis(n, adj, in_adj, rng) if p is None else sample_random_is(n, adj, in_adj, p, rng)
                ok, st, Q = iterated_u_only_repair(n, adj, I0, rng)
                if not ok:
                    cycled += 1
                    continue
                assert is_valid_qk(n, adj, Q)
                c_n = len(n_plus_closed(adj, Q))
                covs.append(c_n)
                steps_list.append(st)
                if c_n <= 3 * k * d:
                    collapsed += 1
            if covs:
                print(f"  [{mode:7s}] collapsed={collapsed}/{trials}, cycled={cycled}/{trials}, "
                      f"avg|N^+[Q]|={sum(covs)/len(covs):.1f} ({sum(covs)/len(covs)/n:.3f}n, max={max(covs)}), "
                      f"avg_steps={sum(steps_list)/len(steps_list):.2f}")
            else:
                print(f"  [{mode:7s}] ALL CYCLED ({cycled}/{trials})!")
