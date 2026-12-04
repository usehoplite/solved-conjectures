import random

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

def sample_random_is(nodes, adj, in_adj, p, rng):
    S = [v for v in nodes if rng.random() < p]
    rng.shuffle(S)
    I = set()
    for v in S:
        if not (adj[v] & I) and not (in_adj[v] & I):
            I.add(v)
    return I

def sample_random_mis(nodes, adj, in_adj, rng):
    order = list(nodes)
    rng.shuffle(order)
    I = set()
    for v in order:
        if not (adj[v] & I) and not (in_adj[v] & I):
            I.add(v)
    return I

def iterated_u_only_repair(n, adj, I0, rng, max_steps=30):
    I = set(I0)
    seen = {frozenset(I): 0}
    for step in range(1, max_steps + 1):
        U = set(range(n)) - n_pp_closed(adj, I)
        if not U:
            return "TERMINATED", step - 1, I
        Q_U = chvatal_lovasz_qk(adj, U, rng)
        assert is_independent(adj, Q_U)
        for u in I:
            assert not (adj[u] & U), "Arc from I to U!"
        killed = set()
        for q in Q_U:
            killed.update(adj[q] & I)
        I = (I - killed) | Q_U
        assert is_independent(adj, I)
        key = frozenset(I)
        if key in seen:
            return f"CYCLED(period={step - seen[key]})", step, I
        seen[key] = step
    return "MAX_STEPS", max_steps, I

def verify_cycling_examples():
    print("=== Part 1: Cycling Counterexamples to Naive Iterated U-Only Repair ===")
    rng = random.Random(7)
    # 1. C_4
    adj_c4 = [{1}, {2}, {3}, {0}]
    status, st, _ = iterated_u_only_repair(4, adj_c4, {0}, rng)
    print(f"  C_4 (n=4, d=1), I0={{0}}: {status} at step {st}")
    assert status == "CYCLED(period=4)"

    # 2. C_7
    adj_c7 = [{(i + 1) % 7} for i in range(7)]
    status, st, _ = iterated_u_only_repair(7, adj_c7, {0, 3}, rng)
    print(f"  C_7 (n=7, d=1), I0={{0,3}}: {status} at step {st}")
    assert status == "CYCLED(period=7)"

    # 3. Exact d-regular oriented blowup C_4[E_d] (d=10, n=40)
    d = 10
    n = 4 * d
    adj_b = [set() for _ in range(n)]
    for b in range(4):
        for i in range(d):
            u = b * d + i
            for j in range(d):
                adj_b[u].add(((b + 1) % 4) * d + j)
    for u in range(n):
        assert len(adj_b[u]) == d
        for v in adj_b[u]:
            assert u not in adj_b[v]
    status, st, _ = iterated_u_only_repair(n, adj_b, {0, 1, 2}, rng)
    print(f"  C_4[E_10] (n=40, exact 10-regular oriented), I0={{0,1,2}}: {status} at step {st}")
    assert status == "CYCLED(period=4)"


def build_D_U_kill_pp(d, m, k, seed=42):
    """
    Exact d-regular oriented digraph D_U_kill^{++(k)}(d, m).
    Requires: 2 <= m <= (d - 3) // 2, 1 <= k, 2*k < d, y = d*m > 2*(d - 2*k).
    Blocks:
      Y: size y = d * m
      For j in 0..k-1:
        A_j: independent, size d
        M_j: independent, size 2*m + 1
        S_j: independent, size d - m
        C_j: independent, size d
    Total n = d*m + k*(3*d + m + 1).
    """
    assert 2 <= m and 2 * m + 1 <= d - 2
    assert 1 <= k and 2 * k < d
    y = d * m
    d_Y = d - 2 * k
    assert y > 2 * d_Y

    rng = random.Random(seed)
    Y = list(range(0, y))
    cur = y
    copies = []
    for j in range(k):
        A = list(range(cur, cur + d)); cur += d
        M = list(range(cur, cur + 2 * m + 1)); cur += (2 * m + 1)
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

    # 1. Internal arcs in Y: (d - 2k)-regular oriented circulant
    half_y = (y - 1) // 2
    offsets = rng.sample(range(1, half_y + 1), d_Y)
    for off in offsets:
        sign = rng.choice([1, -1])
        step = (sign * off) % y
        for idx in range(y):
            add_arc(Y[idx], Y[(idx + step) % y])

    # 2. For each copy j:
    s_len = d - m
    m_len = 2 * m + 1
    for j, (A, M, S, C) in enumerate(copies):
        # 2a. A -> M complete (d x (2m+1))
        for a in A:
            for v in M:
                add_arc(a, v)

        # 2b. A -> S: each a in A sends (d - 2m - 1) out-arcs to S (size d - m), skipping (m + 1) vertices of S.
        # Use rotating window of length (d - 2m - 1) so every s in S gets almost identical in-degree from A!
        deg_a_to_s = d - 2 * m - 1
        s_in_from_a = [0] * s_len
        for i, a in enumerate(A):
            for t in range(deg_a_to_s):
                r = (i + t) % s_len
                add_arc(a, S[r])
                s_in_from_a[r] += 1
        # Total remaining in-arcs needed by S: d*(d - m) - d*(d - 2m - 1) = d*(m + 1) = d*m + d
        rem_s = [d - x for x in s_in_from_a]
        assert sum(rem_s) == d * m + d
        assert all(r >= m + 1 for r in rem_s), f"min rem_s={min(rem_s)}"

        # 2c. M -> S: give each s in S at least 1 in-arc from M, total = d arcs!
        # Specifically, give S[r] m_in[r] arcs from M where m_in[r] >= 1 and sum(m_in) = d,
        # and rem_s[r] - m_in[r] >= m (for Y -> S)!
        m_in = [1] * s_len
        extra = d - s_len  # = m
        # Distribute extra m arcs to vertices with largest rem_s[r]
        order_r = sorted(range(s_len), key=lambda r: rem_s[r], reverse=True)
        for idx in range(extra):
            m_in[order_r[idx % s_len]] += 1
        assert sum(m_in) == d
        assert max(m_in) <= m_len

        m_to_s_cnt = [0] * m_len
        pos = 0
        for r, s in enumerate(S):
            for _ in range(m_in[r]):
                mi = pos % m_len
                add_arc(M[mi], s)
                m_to_s_cnt[mi] += 1
                pos += 1
        assert pos == d

        # 2d. Y -> S: remaining rem_s[r] - m_in[r] in-arcs per S[r], total = d*m = y!
        y_to_s_need = [rem_s[r] - m_in[r] for r in range(s_len)]
        assert sum(y_to_s_need) == y
        assert all(x >= 1 for x in y_to_s_need)
        perm_Y_S = list(Y)
        rng.shuffle(perm_Y_S)
        pos = 0
        for r, s in enumerate(S):
            need = y_to_s_need[r]
            for yv in perm_Y_S[pos : pos + need]:
                add_arc(yv, s)
            pos += need
        assert pos == y

        # 2e. M -> Y: remaining (d - m_to_s_cnt[i]) out-arcs per M[i], total = d*(2m+1) - d = 2*d*m = 2*y!
        # Each y in Y receives EXACTLY 2 in-arcs from M!
        # Since d - m_to_s_cnt[i] <= d < y, round-robin on two independent permutations of Y avoids multi-arcs
        # as long as no M[i] wraps around onto the same yv; just do a single round-robin over Y + Y!
        perm_Y_M = list(Y)
        rng.shuffle(perm_Y_M)
        pos = 0
        for i, v in enumerate(M):
            need = d - m_to_s_cnt[i]
            assert need <= y
            for _ in range(need):
                add_arc(v, perm_Y_M[pos % y])
                pos += 1
        assert pos == 2 * y

        # 2f. S -> C complete ((d - m) x d)
        for s in S:
            for c in C:
                add_arc(s, c)

        # 2g. Y -> C: each yv in Y sends 1 arc to C, each c in C gets m in-arcs from Y
        perm_Y_C = list(Y)
        rng.shuffle(perm_Y_C)
        for i, c in enumerate(C):
            for yv in perm_Y_C[i * m : (i + 1) * m]:
                add_arc(yv, c)

        # 2h. C -> A complete (d x d)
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

def two_in_ball_size(in_adj, v):
    n1 = in_adj[v] | {v}
    n2 = set(n1)
    for u in n1:
        n2.update(in_adj[u])
    return len(n2)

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

def verify_D_U_kill_pp():
    print("\n=== Part 2: D_U_kill^{++(k)}(d, m) Verification ===")
    for (d, m, k) in [(32, 8, 4), (48, 10, 5), (64, 12, 6), (80, 14, 6)]:
        n, adj, in_adj, Y, copies = build_D_U_kill_pp(d, m, k, seed=42)
        gadget_sz = k * (3 * d + m + 1)
        print(f"\n--- D_U_kill++^(k={k})(d={d}, m={m}): n={n}, |Y|={len(Y)}, gadget={gadget_sz} ({gadget_sz/n:.3f}n), d/n^(2/3)={d/(n**(2/3)):.3f} ---")

        # Verify 2-in-ball separation: M_j in S_{2K}, everything else in B_{2K}!
        min_Y = min(two_in_ball_size(in_adj, v) for v in Y[:50])
        min_A = min(two_in_ball_size(in_adj, copies[0][0][i]) for i in range(min(10, d)))
        max_M = max(two_in_ball_size(in_adj, v) for v in copies[0][1])
        min_S = min(two_in_ball_size(in_adj, v) for v in copies[0][2][:15])
        min_C = min(two_in_ball_size(in_adj, v) for v in copies[0][3][:15])
        print(f"  2-in-balls: max|N^--[M]|={max_M} ({max_M/d:.2f}d), "
              f"min|N^--[S]|={min_S} ({min_S/len(Y):.2f}|Y|), "
              f"min|N^--[C]|={min_C} ({min_C/len(Y):.2f}|Y|), "
              f"min|N^--[A]|={min_A} ({min_A/len(Y):.2f}|Y|), "
              f"min|N^--[Y]|={min_Y} ({min_Y/len(Y):.2f}|Y|)")

        # Check Q* = union A_j is a valid QK of D
        Q_star = set()
        for (A, M, S, C) in copies:
            Q_star.update(A)
        assert is_valid_qk(n, adj, Q_star)
        print(f"  Q* = U A_j: valid QK, |N^+[Q*]| = {len(n_plus_closed(adj, Q_star))} ({len(n_plus_closed(adj, Q_star))/n:.3f}n)")

        # Check true r_V >= |Y| via Q_big = M_0 U C_0 U (union_{j>=1} A_j)
        Q_big = set(copies[0][1]) | set(copies[0][3])
        for j in range(1, k):
            Q_big.update(copies[j][0])
        assert is_valid_qk(n, adj, Q_big)
        print(f"  Q_big = M_0 U C_0 U A_{{>=1}}: valid QK, |N^+[Q_big]| = {len(n_plus_closed(adj, Q_big))} ({len(n_plus_closed(adj, Q_big))/n:.3f}n)")

        # Theorem 1 check
        rounds, t_sz, r_sz = test_theorem1(n, adj, in_adj, K=3*d)
        print(f"  Theorem 1 (K=3d): rounds={rounds}, |T*|={t_sz}, |R*|={r_sz}")
        assert r_sz == 0

        # Define B_2K = V \ union M_j
        all_M = set()
        for (_, M, _, _) in copies:
            all_M.update(M)
        B_2K = [v for v in range(n) if v not in all_M]
        all_V = list(range(n))

        rng = random.Random(123)
        for label, nodes, p in [
            ("p=0.5/d (V)", all_V, 0.5 / d),
            ("p=1.0/d (V)", all_V, 1.0 / d),
            ("p=2.0/d (V)", all_V, 2.0 / d),
            ("MIS (V)    ", all_V, None),
            ("MIS (B_2K) ", B_2K, None),
        ]:
            covs = []
            q_in_Y_zero = 0
            collapsed = 0
            trials = 40
            for _ in range(trials):
                I0 = sample_random_mis(nodes, adj, in_adj, rng) if p is None else sample_random_is(nodes, adj, in_adj, p, rng)
                status, st, Q = iterated_u_only_repair(n, adj, I0, rng)
                assert status == "TERMINATED" and is_valid_qk(n, adj, Q)
                c_n = len(n_plus_closed(adj, Q))
                covs.append(c_n)
                if not (Q & set(Y)):
                    q_in_Y_zero += 1
                if c_n <= gadget_sz:
                    collapsed += 1
            print(f"  [{label}] Y-wiped={q_in_Y_zero}/{trials}, collapsed<=gadget={collapsed}/{trials}, "
                  f"avg|N^+[Q]|={sum(covs)/trials:.1f} ({sum(covs)/trials/n:.3f}n)")

if __name__ == "__main__":
    verify_cycling_examples()
    verify_D_U_kill_pp()
