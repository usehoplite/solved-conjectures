import random

def build_D_U_kill_star(d, m, k, seed=42):
    """
    Exact d-regular oriented digraph D_U_kill^{*(k)}(d, m).
    Requires: 2 <= m <= d - 2, 1 <= k < d, d*(m - 1) > 2*(d - k).
    Blocks:
      Y: size y = d * (m - 1)
      For j in 0..k-1:
        A_j: independent, size d
        M_j: independent, size m
        S_j: independent, size d - m + 1
        C_j: independent, size d
    Total n = d*(m - 1) + k*(3*d + 1).
    """
    assert 2 <= m <= d - 2
    assert 1 <= k < d
    y = d * (m - 1)
    d_Y = d - k
    assert y > 2 * d_Y

    rng = random.Random(seed)
    Y = list(range(0, y))
    cur = y
    copies = []
    for j in range(k):
        A = list(range(cur, cur + d)); cur += d
        M = list(range(cur, cur + m)); cur += m
        S = list(range(cur, cur + d - m + 1)); cur += (d - m + 1)
        C = list(range(cur, cur + d)); cur += d
        copies.append((A, M, S, C))
    n = cur

    adj = [set() for _ in range(n)]
    def add_arc(u, v):
        assert u != v
        assert u not in adj[v]
        assert v not in adj[u]
        adj[u].add(v)

    # 1. Internal arcs in Y: (d - k)-regular oriented circulant
    half_y = (y - 1) // 2
    offsets = rng.sample(range(1, half_y + 1), d_Y)
    for off in offsets:
        sign = rng.choice([1, -1])
        step = (sign * off) % y
        for idx in range(y):
            add_arc(Y[idx], Y[(idx + step) % y])

    # 2. For each copy j:
    s_len = d - m + 1
    for j, (A, M, S, C) in enumerate(copies):
        # 2a. A -> M complete (d x m)
        for a in A:
            for v in M:
                add_arc(a, v)
        # 2b. A -> S: each a_i skips S[i % s_len], sends arcs to all other (d - m) vertices of S!
        # Then S[r] is skipped by ceil(d/s_len) or floor(d/s_len) vertices of A (each >= 1 since d >= s_len!).
        skipped_cnt = [0] * s_len
        for i, a in enumerate(A):
            skip = i % s_len
            skipped_cnt[skip] += 1
            for r, s in enumerate(S):
                if r != skip:
                    add_arc(a, s)
        assert sum(skipped_cnt) == d
        assert all(cnt >= 1 for cnt in skipped_cnt)

        # 2c. M -> S: give each S[r] exactly skipped_cnt[r] in-arcs from M!
        # Total = d arcs, distributed evenly across M (each v in M sends floor/ceil(d/m) arcs to S).
        # Note skipped_cnt[r] <= ceil(d / (d - m + 1)) <= m (since m >= 2 and d - m + 1 >= 3 => ceil(d/(d-m+1)) <= m?
        # Wait: if m = 2, d/(d-1) <= 2 = m! Always true for 2 <= m <= d - 2!).
        assert max(skipped_cnt) <= m, f"max skipped_cnt={max(skipped_cnt)} > m={m}"
        m_to_s_cnt = [0] * m
        pos = 0
        for r, s in enumerate(S):
            for _ in range(skipped_cnt[r]):
                m_idx = pos % m
                add_arc(M[m_idx], s)
                m_to_s_cnt[m_idx] += 1
                pos += 1
        assert pos == d

        # 2d. M -> Y: remaining (d - m_to_s_cnt[i]) out-arcs of M[i] partition Y!
        # Total = d*m - d = d*(m - 1) = y.
        perm_Y_M = list(Y)
        rng.shuffle(perm_Y_M)
        pos = 0
        for i, v in enumerate(M):
            need = d - m_to_s_cnt[i]
            for u in perm_Y_M[pos : pos + need]:
                add_arc(v, u)
            pos += need
        assert pos == y

        # 2e. S -> C complete ((d - m + 1) x d)
        for s in S:
            for c in C:
                add_arc(s, c)

        # 2f. Y -> C: each yv in Y sends 1 arc to C, each c in C gets (m - 1) in-arcs from Y
        perm_Y_C = list(Y)
        rng.shuffle(perm_Y_C)
        for i, c in enumerate(C):
            for yv in perm_Y_C[i * (m - 1) : (i + 1) * (m - 1)]:
                add_arc(yv, c)

        # 2g. C -> A complete (d x d)
        for c in C:
            for a in A:
                add_arc(c, a)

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

def monotone_shrinking_u_repair(n, adj, I0, rng):
    I = set(I0)
    steps = 0
    while True:
        W = set(range(n)) - n_pp_closed(adj, I)
        if not W:
            return steps, I
        Q_W = chvatal_lovasz_qk(adj, W, rng)
        killed = set()
        for q in Q_W:
            killed.update(adj[q] & I)
        if not killed:
            Q = I | Q_W
            assert is_valid_qk(n, adj, Q)
            return steps, Q
        I = I - killed
        steps += 1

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
    # Scale up m relative to k so that 3*k*d / n is SMALL!
    for (d, m, k) in [(24, 16, 2), (32, 24, 3), (48, 36, 4), (64, 48, 5)]:
        n, adj, in_adj, Y, copies = build_D_U_kill_star(d, m, k, seed=42)
        gadget_sz = k * (3 * d + 1)
        print(f"\n=== D_U_kill*^(k={k})(d={d}, m={m}): n={n}, |Y|={len(Y)}, gadget={gadget_sz} ({gadget_sz/n:.3f}n), d/n^(2/3)={d/(n**(2/3)):.3f} ===")

        Q_star = set()
        for (A, M, S, C) in copies:
            Q_star.update(A)
        assert is_valid_qk(n, adj, Q_star)
        print(f"  Q* = U A_j: valid QK, |N^+[Q*]| = {len(n_plus_closed(adj, Q_star))} ({len(n_plus_closed(adj, Q_star))/n:.3f}n)")

        rounds, t_sz, r_sz = test_theorem1(n, adj, in_adj, K=4*d)
        print(f"  Theorem 1 (K=4d): rounds={rounds}, |T*|={t_sz}, |R*|={r_sz}")

        rng = random.Random(123)
        for mode, p in [("p=0.5/d", 0.5/d), ("p=1.0/d", 1.0/d), ("p=2.0/d", 2.0/d), ("MIS", None)]:
            covs = []
            steps_list = []
            collapsed = 0
            cycled = 0
            trials = 50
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
                if c_n <= gadget_sz:
                    collapsed += 1
            print(f"  [{mode:7s}] collapsed={collapsed}/{trials}, cycled={cycled}/{trials}, "
                  f"avg|N^+[Q]|={sum(covs)/len(covs):.1f} ({sum(covs)/len(covs)/n:.3f}n, max={max(covs)}), "
                  f"avg_steps={sum(steps_list)/len(steps_list):.2f}")
