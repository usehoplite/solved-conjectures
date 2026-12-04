import random
from collections import deque

def build_D_U_kill(d, m, k, seed=42):
    """
    Build exact d-regular oriented digraph D_U_kill^(k)(d, m).
    Requires: d even, m even, 2 <= m <= d - 2, k < d, y = d * m > 2*(d - k).
    Blocks:
      Y: size y = d * m
      For j in 0..k-1:
        q_j: 1 vertex (source in D[A_j])
        A_j': 2*d vertices
        C_j: d vertices
        M_j: m vertices
    Total n = d*m + k*(3*d + 1 + m).
    """
    assert d % 2 == 0 and m % 2 == 0
    assert 2 <= m <= d - 2
    assert k < d
    y = d * m
    assert y > 2 * (d - k)

    rng = random.Random(seed)

    # Assign vertex indices
    Y = list(range(0, y))
    cur = y
    copies = []
    for j in range(k):
        q = cur; cur += 1
        Ap = list(range(cur, cur + 2 * d)); cur += 2 * d
        C = list(range(cur, cur + d)); cur += d
        M = list(range(cur, cur + m)); cur += m
        copies.append((q, Ap, C, M))
    n = cur

    adj = [set() for _ in range(n)]

    def add_arc(u, v):
        assert u != v, f"self-loop at {u}"
        assert u not in adj[v], f"2-cycle {u} <-> {v}"
        assert v not in adj[u], f"duplicate arc {u} -> {v}"
        adj[u].add(v)

    # 1. Internal arcs in Y: (d - k)-regular oriented expander-like circulant
    # Pick d - k distinct offsets from {1, ..., (y-1)//2} with random signs
    half_y = (y - 1) // 2
    assert d - k <= half_y
    offsets = rng.sample(range(1, half_y + 1), d - k)
    for off in offsets:
        sign = rng.choice([1, -1])
        step = (sign * off) % y
        for idx in range(y):
            add_arc(Y[idx], Y[(idx + step) % y])

    # 2. For each copy j:
    for j, (q, Ap, C, M) in enumerate(copies):
        # 2a. M_j -> Y: each v in M_j gets d distinct vertices of Y (partition of Y)
        perm_Y_in = list(Y)
        rng.shuffle(perm_Y_in)
        for i, v in enumerate(M):
            for u in perm_Y_in[i * d : (i + 1) * d]:
                add_arc(v, u)

        # 2b. Y -> C_j: each y_v in Y sends 1 arc to C_j, each c in C_j gets m in-arcs
        perm_Y_out = list(Y)
        rng.shuffle(perm_Y_out)
        for i, u in enumerate(C):
            for yv in perm_Y_out[i * m : (i + 1) * m]:
                add_arc(yv, u)

        # 2c. q -> M_j (all m vertices)
        for v in M:
            add_arc(q, v)

        # 2d. C_j -> q (all d vertices)
        for u in C:
            add_arc(u, q)

        # 2e. q -> d - m evenly spaced vertices of Ap
        for idx in range(d - m):
            add_arc(q, Ap[(idx * 2 * d) // (d - m)])

        # 2f. Ap -> M_j: each v in M_j needs d - 1 in-arcs from Ap (size 2d).
        # Distribute evenly across Ap using a rotating window of size d - 1.
        # Total arcs = m*(d-1). Each vertex in Ap gets floor or ceil of m*(d-1)/(2d).
        pos = 0
        for v in M:
            for _ in range(d - 1):
                add_arc(Ap[pos], v)
                pos = (pos + 1) % (2 * d)

        # 2g. C_j -> Ap and Ap -> C_j (disjoint, no 2-cycles):
        # For u_idx in 0..d-1:
        #   out to Ap[(2*u_idx + t) % (2d)] for t in 0..d-2  (d-1 arcs)
        #   in from Ap[(2*u_idx + d - 1 + t) % (2d)] for t in 0..d-m-1 (d-m arcs)
        for u_idx, u in enumerate(C):
            for t in range(d - 1):
                add_arc(u, Ap[(2 * u_idx + t) % (2 * d)])
            for t in range(d - m):
                add_arc(Ap[(2 * u_idx + d - 1 + t) % (2 * d)], u)

        # 2h. Internal arcs inside Ap (size 2d) to complete exact d-regularity!
        # Compute remaining out-degree and in-degree needed for each x in Ap
        in_deg = [0] * n
        for u in range(n):
            for v in adj[u]:
                in_deg[v] += 1

        rem_out = [d - len(adj[x]) for x in Ap]
        rem_in = [d - in_deg[x] for x in Ap]
        assert sum(rem_out) == sum(rem_in)
        assert all(r >= 0 for r in rem_out) and all(r >= 0 for r in rem_in)

        # Start with a circulant of degree b = max(0, min(min(rem_out), min(rem_in)) - 2)
        b = max(0, min(min(rem_out), min(rem_in)) - 2)
        assert b < d, f"b={b} too large for oriented circulant on 2d={2*d}"
        # Use offsets 1..b
        for idx in range(2 * d):
            for off in range(1, b + 1):
                add_arc(Ap[idx], Ap[(idx + off) % (2 * d)])
                rem_out[idx] -= 1
                rem_in[(idx + off) % (2 * d)] -= 1

        # Remaining excess is small (0, 1, or 2 per vertex!).
        # Solve with Dinic max-flow on bipartite (left=Ap with cap rem_out, right=Ap with cap rem_in)
        # allowed edges (i, j) where i != j and neither Ap[i]->Ap[j] nor Ap[j]->Ap[i] exists.
        # To prevent adding both i->j and j->i simultaneously, only allow pairs with (j - i) % (2d) in {b+1, ..., d-1}
        # plus if needed (j - i) == d (oriented one way: i < d -> i + d).
        # Let's check: for each unordered pair {i, j} not yet used, orient it ONE way?
        # Even better: use greedy/augmenting-path matching on unused unordered pairs, checking no 2-cycles!
        # Since rem_out[i], rem_in[i] <= 2 and each vertex has >= d - 2b + ... unused neighbors:
        # Let's just pick an arbitrary fixed tournament orientation on the remaining unused pairs?
        # Better: orient (i -> j) if (j - i) % (2d) in {b+1, ..., d-1}, or (i < d and j == i + d),
        # and run Dinic! If max-flow < sum(rem_out), flip some orientations.
        # Actually, since every remaining pair has BOTH orientations available, let's check Dinic on
        # a single fixed acyclic/circulant orientation of the remaining pairs:
        # Specifically, allowed offsets: {b+1, ..., d-1} (size d - 1 - b, each vertex has d-1-b out and d-1-b in!).
        # Since b >= d/2 - 2, d - 1 - b >= d/2 - 1 >> 2!
        # That means EVERY vertex has >= d/2 - 1 allowed out-neighbors and >= d/2 - 1 allowed in-neighbors,
        # and NO pair (i, j) and (j, i) are both allowed!
        # So Dinic is GUARANTEED to find a valid oriented realization with ZERO 2-cycles!
        need = sum(rem_out)
        if need > 0:
            S_node = 4 * d
            T_node = 4 * d + 1
            num_nodes = 4 * d + 2
            g = [[] for _ in range(num_nodes)]

            def add_flow_edge(u, v, cap):
                g[u].append([v, cap, len(g[v])])
                g[v].append([u, 0, len(g[u]) - 1])

            for i in range(2 * d):
                if rem_out[i] > 0:
                    add_flow_edge(S_node, i, rem_out[i])
                if rem_in[i] > 0:
                    add_flow_edge(2 * d + i, T_node, rem_in[i])

            allowed_offs = list(range(b + 1, d))
            for i in range(2 * d):
                for off in allowed_offs:
                    j_idx = (i + off) % (2 * d)
                    add_flow_edge(i, 2 * d + j_idx, 1)
                if i < d:
                    add_flow_edge(i, 2 * d + (i + d), 1)

            # Dinic
            flow = 0
            while True:
                level = [-1] * num_nodes
                level[S_node] = 0
                dq = deque([S_node])
                while dq:
                    u = dq.popleft()
                    for v, cap, _ in g[u]:
                        if cap > 0 and level[v] < 0:
                            level[v] = level[u] + 1
                            dq.append(v)
                if level[T_node] < 0:
                    break
                it = [0] * num_nodes
                def dfs(u, pushed):
                    if u == T_node:
                        return pushed
                    while it[u] < len(g[u]):
                        e = g[u][it[u]]
                        v, cap, rev = e
                        if cap > 0 and level[v] == level[u] + 1:
                            tr = dfs(v, min(pushed, cap))
                            if tr > 0:
                                e[1] -= tr
                                g[v][rev][1] += tr
                                return tr
                        it[u] += 1
                    return 0
                while True:
                    pushed = dfs(S_node, 10**9)
                    if pushed == 0:
                        break
                    flow += pushed

            assert flow == need, f"Dinic failed: flow={flow} != need={need}"
            for i in range(2 * d):
                for v, cap, rev in g[i]:
                    if 2 * d <= v < 4 * d and cap == 0:
                        j_idx = v - 2 * d
                        add_arc(Ap[i], Ap[j_idx])

    # Verify exact d-regularity & oriented
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        assert len(adj[u]) == d, f"out-deg({u}) = {len(adj[u])} != {d}"
        for v in adj[u]:
            assert u != v
            assert u not in adj[v]
            in_adj[v].add(u)
    for v in range(n):
        assert len(in_adj[v]) == d, f"in-deg({v}) = {len(in_adj[v])} != {d}"

    return n, adj, in_adj, Y, copies


def n_plus_closed(adj, S):
    res = set(S)
    for u in S:
        res.update(adj[u])
    return res

def n_pp_closed(adj, S):
    n1 = n_plus_closed(adj, S)
    return n_plus_closed(adj, n1)

def is_independent(adj, S):
    S_set = set(S)
    for u in S_set:
        if adj[u] & S_set:
            return False
    return True

def is_valid_qk(n, adj, Q):
    return is_independent(adj, Q) and len(n_pp_closed(adj, Q)) == n

def chvatal_lovasz_qk(adj, sub_nodes, rng):
    """Standard Chvatal-Lovasz recursive QK on induced subgraph D[sub_nodes]."""
    sub = set(sub_nodes)
    if not sub:
        return set()
    # Pick a random vertex v in sub
    v = rng.choice(list(sub))
    rem = sub - {v} - (adj[v] & sub)
    Q_rem = chvatal_lovasz_qk(adj, rem, rng)
    # Check if v has an in-neighbor in Q_rem (already impossible? No: Q_rem is in sub \ N^+[v], so v has NO out-arc to Q_rem,
    # but Q_rem CAN have an arc to v!)
    # If Q_rem has an arc to v, then v is 1-dominated by Q_rem, so Q_rem is already a QK of sub!
    for q in Q_rem:
        if v in adj[q]:
            return Q_rem
    return Q_rem | {v}

def sample_random_is(n, adj, in_adj, p, rng):
    """Sample each vertex independently with prob p, then remove both endpoints of internal arcs (or greedy clean)."""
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

def iterated_u_only_repair(n, adj, I0, rng, max_steps=50):
    I = set(I0)
    for step in range(max_steps):
        cov2 = n_pp_closed(adj, I)
        U = set(range(n)) - cov2
        if not U:
            return True, step, I
        Q_U = chvatal_lovasz_qk(adj, U, rng)
        assert is_independent(adj, Q_U)
        # Check zero arcs from I to U
        for u in I:
            assert not (adj[u] & U), "Bug: arc from I to U!"
        # Kill I cap N^+(Q_U)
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
        cov2 = n_pp_closed(adj, I)
        W = set(range(n)) - cov2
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
    """Peel v not in T with |N^--[v] cap R| < K into T, delete N^+[v] from R."""
    R = set(range(n))
    T = set()
    rounds = 0
    while True:
        to_peel = []
        for v in range(n):
            if v in T:
                continue
            # compute N^--[v] cap R
            n1 = (in_adj[v] | {v})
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
    for (d, m, k) in [(24, 6, 1), (24, 6, 3), (32, 8, 4), (48, 8, 6)]:
        n, adj, in_adj, Y, copies = build_D_U_kill(d, m, k, seed=42)
        print(f"\n=== D_U_kill^(k={k})(d={d}, m={m}): n={n}, d/n^(2/3)={d/(n**(2/3)):.3f}, k*d/n={k*d/n:.3f} ===")

        # Check Q* = {q_j} is a valid QK of D
        Q_star = {c[0] for c in copies}
        assert is_valid_qk(n, adj, Q_star)
        print(f"  Q* = {{q_j}}: valid QK, |N^+[Q*]| = {len(n_plus_closed(adj, Q_star))} = {len(n_plus_closed(adj, Q_star))/d:.2f}*d")

        # Check Theorem 1 with K = 4*d (much smaller than 64*d*ln(4n)!)
        rounds, t_sz, r_sz = test_theorem1(n, adj, in_adj, K=4*d)
        print(f"  Theorem 1 (K=4d): rounds={rounds}, |T*|={t_sz}, |R*|={r_sz}")

        rng = random.Random(123)
        for mode, p in [("p=0.5/d", 0.5/d), ("p=1.0/d", 1.0/d), ("p=2.0/d", 2.0/d), ("MIS", None)]:
            covs_naive = []
            steps_naive = []
            covs_mono = []
            collapsed_naive = 0
            trials = 25
            for t in range(trials):
                I0 = sample_random_mis(n, adj, in_adj, rng) if p is None else sample_random_is(n, adj, in_adj, p, rng)
                ok, st, Q = iterated_u_only_repair(n, adj, I0, rng)
                assert ok and is_valid_qk(n, adj, Q)
                c_n = len(n_plus_closed(adj, Q))
                covs_naive.append(c_n)
                steps_naive.append(st)
                if c_n <= k * (3*d + 1 + m):
                    collapsed_naive += 1
                st_m, Q_m = monotone_shrinking_u_repair(n, adj, I0, rng)
                covs_mono.append(len(n_plus_closed(adj, Q_m)))
            print(f"  [{mode:7s}] Naive U-Repair: collapsed={collapsed_naive}/{trials}, "
                  f"avg|N^+[Q]|={sum(covs_naive)/trials:.1f} ({sum(covs_naive)/trials/n:.3f}n, max={max(covs_naive)}), "
                  f"avg_steps={sum(steps_naive)/trials:.2f} | "
                  f"Mono-Shrink avg|N^+[Q]|={sum(covs_mono)/trials:.1f} ({sum(covs_mono)/trials/n:.3f}n)")
