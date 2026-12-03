#!/usr/bin/env python3
"""
Verification suite for the Reverse-Lifting Lemma, its Iterated Surplus Formula,
rescue of D_collapse(m), and the exact d-regular oriented iterated-collapse
construction D_collapse^{iter}(p, s).
"""

import random


def verify_digraph_basic(n, out_adj, require_oriented=True, require_regular_d=None):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        assert u not in out_adj[u], f"Loop at {u}"
        for v in out_adj[u]:
            assert 0 <= v < n
            if require_oriented:
                assert u not in out_adj[v], f"2-cycle between {u} and {v}"
            in_adj[v].add(u)
    out_degs = [len(out_adj[u]) for u in range(n)]
    in_degs = [len(in_adj[u]) for u in range(n)]
    if require_regular_d is not None:
        assert all(d == require_regular_d for d in out_degs), (
            f"Out-deg mismatch: min={min(out_degs)}, max={max(out_degs)}, want={require_regular_d}"
        )
        assert all(d == require_regular_d for d in in_degs), (
            f"In-deg mismatch: min={min(in_degs)}, max={max(in_degs)}, want={require_regular_d}"
        )
    return in_adj, out_degs, in_degs


def is_independent(Q, out_adj):
    Qset = set(Q)
    for u in Qset:
        if out_adj[u] & Qset:
            return False
    return True


def closed_out_nbr(Q, out_adj, sub=None):
    res = set(Q)
    for u in Q:
        if sub is None:
            res |= out_adj[u]
        else:
            res |= (out_adj[u] & sub)
    return res


def closed_out_2ball(Q, out_adj, sub=None):
    n1 = closed_out_nbr(Q, out_adj, sub)
    res = set(n1)
    for u in n1:
        if sub is None:
            res |= out_adj[u]
        else:
            res |= (out_adj[u] & sub)
    return res


def is_qk(Q, out_adj, sub=None):
    V = set(range(len(out_adj))) if sub is None else set(sub)
    Qset = set(Q)
    if not Qset.issubset(V):
        return False
    if not is_independent(Qset, out_adj):
        return False
    return closed_out_2ball(Qset, out_adj, V) == V


def greedy_qk(out_adj, sub):
    """Standard Chvatal-Lovasz recursive QK on induced subgraph sub."""
    rem = set(sub)
    if not rem:
        return set()
    stack = []
    cur = set(rem)
    while cur:
        v = next(iter(cur))
        stack.append(v)
        cur -= ({v} | (out_adj[v] & cur))
    Q = set()
    for v in reversed(stack):
        if not any(v in out_adj[u] for u in Q):
            Q.add(v)
    return Q


def reverse_lift(Q_star, Q_R, out_adj):
    r"""Exact Reverse-Lifting: Q = Q_R U (Q* \ N^+(Q_R))."""
    n_plus_QR = set()
    for u in Q_R:
        n_plus_QR |= out_adj[u]
    return set(Q_R) | (set(Q_star) - n_plus_QR)


def in_2ball_sizes(out_adj, in_adj, sub):
    """Compute |N^{--}_{D[sub]}[w]| for all w in sub."""
    sub = set(sub)
    res = {}
    for w in sub:
        in1 = in_adj[w] & sub
        ball = {w} | in1
        for u in in1:
            ball |= (in_adj[u] & sub)
        res[w] = len(ball)
    return res


def make_D_collapse(m):
    """Exact d-regular (d = m^2, n = m^3 + m^2 + m) loopless digraph D_collapse(m)."""
    d = m * m
    n = m * m * m + m * m + m
    out_adj = [set() for _ in range(n)]

    def q_id(j):
        return j

    def y_id(idx):
        return m + idx

    def r_id(j, u):
        return m + m * m + j * m * m + u

    for j in range(m):
        for idx in range(m * m):
            out_adj[q_id(j)].add(y_id(idx))

    for j in range(m):
        for u in range(m * m):
            out_adj[r_id(j, u)].add(q_id(j))

    for j in range(m):
        for u in range(m * m):
            for step in range(1, m * m - m + 1):
                out_adj[r_id(j, u)].add(r_id(j, (u + step) % (m * m)))

    for j in range(m):
        for u in range(m * m):
            for k in range(m - 1):
                y_idx = (u + k * m + j) % (m * m)
                out_adj[r_id(j, u)].add(y_id(y_idx))

    for j in range(m):
        for y_idx in range(m * m):
            for k in range(m):
                u = (y_idx + k * m) % (m * m)
                out_adj[y_id(y_idx)].add(r_id(j, u))

    Q_star = {q_id(j) for j in range(m)}
    Y = {y_id(idx) for idx in range(m * m)}
    R = {r_id(j, u) for j in range(m) for u in range(m * m)}
    return n, d, out_adj, Q_star, Y, R


def make_D_collapse_iter(p, s=6):
    """
    Exact d-regular ORIENTED iterated-collapse digraph D_collapse^{iter}(p, s):
      p >= 2 super-columns, s >= 6 columns per super-column,
      m = s * p, t = m // 2 + 1, b = 2 * m, d = (t - 1) * (2 * m + s) ~ m^2.
      |Q_i| = m, |Y_i| = 2 m^2, n = t * (2 m^2 + m) ~ m^3.
      Q_j -> Q_i (j > i) is complete WITHIN each super-column S_r, so:
        - |N^{--}_{D_i}[q]| <= |S_r| + |Q| + |hubs| = O(d) << 2K for q in Q_i,
        - |N^{--}_{D_i}[q]| = Omega(n) >> 2K for q in Q_{>i} (via global hubs y*_{i,c}),
        - |N^{--}_{D_i}[y]| = Omega(n) >> 2K for y in Y_{i..t/2},
        - Reverse-Lifting Q_{t-1} back to D_0 kills every Q_i (i < t-1) and returns Q_{t-1}!
    """
    assert p >= 2
    m = s * p
    assert m % 2 == 0
    t = m // 2 + 1
    b = 2 * m
    d = (t - 1) * (2 * m + s)

    n_Q = t * m
    n_Y = t * m * b
    n = n_Q + n_Y
    out_adj = [set() for _ in range(n)]

    def q_id(i, a):
        return i * m + a

    def y_id(i, a, u):
        return n_Q + i * (m * b) + a * b + u

    # 1. Q_j -> Q_i (j > i): complete WITHIN each super-column S_r
    for j in range(t):
        for i in range(j):
            for r in range(p):
                cols = range(r * s, (r + 1) * s)
                for a in cols:
                    for c in cols:
                        out_adj[q_id(j, a)].add(q_id(i, c))

    # 2. Q_i -> Y_i: each q_{i,a} sends d - i*s arcs to Y_i (round-robin across super-columns)
    for i in range(t):
        rem_q = d - i * s
        assert 0 < rem_q <= m * b
        ptr = 0
        Y_i_list = [
            y_id(i, r * s + c, u)
            for u in range(b)
            for c in range(s)
            for r in range(p)
        ]
        L = len(Y_i_list)
        for a in range(m):
            for _ in range(rem_q):
                out_adj[q_id(i, a)].add(Y_i_list[ptr % L])
                ptr += 1

    # 3. Y_{j,a} -> q_{i,a} (j > i): complete
    for j in range(t):
        for i in range(j):
            for a in range(m):
                for u in range(b):
                    out_adj[y_id(j, a, u)].add(q_id(i, a))

    # 4. Hubs y*_{l, c} (u = 0) -> q_{i, a} (l < i, ALL c in 0..m-1): complete
    for l in range(t):
        for i in range(l + 1, t):
            for c in range(m):
                for a in range(m):
                    out_adj[y_id(l, c, 0)].add(q_id(i, a))

    # 5. Non-hub balancing from Y_{l, a} (u = 1..m+s) -> q_{i, a} (l < i)
    # Note: 1 <= m + s <= 2*m - 1 = b - 1 since m = s*p >= 2*s.
    assert m + s <= b - 1
    for l in range(t):
        for i in range(l + 1, t):
            for a in range(m):
                for u in range(1, m + s + 1):
                    out_adj[y_id(l, a, u)].add(q_id(i, a))

    in_deg = [0] * n
    for u in range(n):
        for v in out_adj[u]:
            in_deg[v] += 1
    for i in range(t):
        for a in range(m):
            v = q_id(i, a)
            assert len(out_adj[v]) == d, f"q({i},{a}) out={len(out_adj[v])} != {d}"
            assert in_deg[v] == d, f"q({i},{a}) in={in_deg[v]} != {d}"

    # 6. Fill Y -> Y arcs independently inside each super-column S_r cap Y.
    for r in range(p):
        cols = list(range(r * s, (r + 1) * s))
        verts = [y_id(i, a, u) for i in range(t) for a in cols for u in range(b)]
        out_need = {v: d - len(out_adj[v]) for v in verts}
        in_need = {v: d - in_deg[v] for v in verts}
        assert sum(out_need.values()) == sum(in_need.values())
        assert all(v >= 0 for v in out_need.values())
        assert all(v >= 0 for v in in_need.values())

        layer_verts = [
            [y_id(i, a, u) for a in cols for u in range(b)]
            for i in range(t)
        ]
        # (b') Ensure Y_i -> every vertex in Y_j (j > i) inside S_r
        for i in range(t):
            src_list = layer_verts[i]
            L_src = len(src_list)
            ptr = 0
            for j in range(i + 1, t):
                for dst in layer_verts[j]:
                    while out_need[src_list[ptr % L_src]] == 0:
                        ptr += 1
                    src = src_list[ptr % L_src]
                    ptr += 1
                    out_adj[src].add(dst)
                    out_need[src] -= 1
                    in_need[dst] -= 1

        # (a') Give each hub y*_{i,a} (i < t-1) lots of in-arcs from higher layers j > i
        for i in range(t - 1):
            higher = [v for j in range(i + 1, t) for v in layer_verts[j]]
            higher.sort(key=lambda v: -out_need[v])
            ptr = 0
            for a in cols:
                h = y_id(i, a, 0)
                target = min(in_need[h], (len(higher) // s) - 2)
                added = 0
                scanned = 0
                while added < target and scanned < len(higher):
                    v = higher[ptr % len(higher)]
                    ptr += 1
                    scanned += 1
                    if out_need[v] > 0 and h not in out_adj[v] and v not in out_adj[h]:
                        out_adj[v].add(h)
                        out_need[v] -= 1
                        in_need[h] -= 1
                        added += 1

        # Fill remaining (out_need, in_need) as a simple oriented digraph on verts.
        # Track flexible arcs added in this phase so 2-switches never break (a')/(b').
        flex_arcs = []
        while True:
            u = max(verts, key=lambda v: out_need[v])
            if out_need[u] == 0:
                break
            cands = [
                v for v in verts
                if v != u and in_need[v] > 0 and v not in out_adj[u] and u not in out_adj[v]
            ]
            if cands:
                cands.sort(key=lambda v: -in_need[v])
                take = min(out_need[u], len(cands))
                for v in cands[:take]:
                    out_adj[u].add(v)
                    flex_arcs.append((u, v))
                    in_need[v] -= 1
                    out_need[u] -= 1
            else:
                v_targets = [v for v in verts if in_need[v] > 0]
                assert v_targets, "No v with in_need > 0 while out_need > 0!"
                v = max(v_targets, key=lambda w: in_need[w])
                swapped = False
                for idx, (x, y) in enumerate(flex_arcs):
                    if (
                        y != u and x != v and x != u and y != v
                        and y not in out_adj[u] and u not in out_adj[y]
                        and v not in out_adj[x] and x not in out_adj[v]
                    ):
                        out_adj[x].remove(y)
                        out_adj[u].add(y)
                        out_adj[x].add(v)
                        flex_arcs[idx] = (u, y)
                        flex_arcs.append((x, v))
                        out_need[u] -= 1
                        in_need[v] -= 1
                        swapped = True
                        break
                assert swapped, f"2-switch failed for u={u}, v={v}"

        assert all(v == 0 for v in out_need.values())
        assert all(v == 0 for v in in_need.values())

    Q_layers = [{q_id(i, a) for a in range(m)} for i in range(t)]
    Y_layers = [{y_id(i, a, u) for a in range(m) for u in range(b)} for i in range(t)]
    return n, d, t, m, b, out_adj, Q_layers, Y_layers


def test_random_reverse_lifting():
    print("=== 1. Random Digraph Verification of Reverse-Lifting & Iterated Surplus ===")
    rng = random.Random(42)
    for trial in range(30):
        n = rng.randint(15, 40)
        p = rng.uniform(0.1, 0.35)
        out_adj = [set() for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    out_adj[u].add(v)

        rem = set(range(n))
        Q_seq = []
        for _ in range(4):
            if not rem:
                break
            cand = list(rem)
            rng.shuffle(cand)
            Qi = set()
            for v in cand:
                if not (out_adj[v] & Qi) and not any(v in out_adj[u] for u in Qi):
                    Qi.add(v)
                    if len(Qi) >= max(1, len(rem) // 8):
                        break
            Ai = closed_out_nbr(Qi, out_adj, rem)
            Q_seq.append(Qi)
            rem = rem - Ai

        Qt = greedy_qk(out_adj, rem)
        assert is_qk(Qt, out_adj, rem)

        Q_cur = set(Qt)
        for Qi in reversed(Q_seq):
            Q_cur = reverse_lift(Qi, Q_cur, out_adj)

        assert is_qk(Q_cur, out_adj), f"Reverse-lifted Q not a QK on trial {trial}"
        cov = closed_out_nbr(Q_cur, out_adj)
        cov_t = closed_out_nbr(Qt, out_adj, rem)
        union_Q = set().union(*Q_seq) if Q_seq else set()
        assert union_Q.issubset(cov)
        assert cov_t.issubset(cov)
        assert len(cov) >= len(cov_t) + len(union_Q)
    print("  30/30 random digraph trials PASSED exact QK + disjoint surplus bound.")


def test_D_collapse_rescue():
    print("\n=== 2. One-Step Reverse-Lifting Rescue of D_collapse(m) ===")
    for m in [4, 5, 6]:
        n, d, out_adj, Q_star, Y, R = make_D_collapse(m)
        verify_digraph_basic(n, out_adj, require_oriented=False, require_regular_d=d)
        assert is_qk(Q_star, out_adj)
        A0 = closed_out_nbr(Q_star, out_adj)
        assert A0 == Q_star | Y
        R_rem = set(range(n)) - A0
        assert R_rem == R

        Q_R = greedy_qk(out_adj, R_rem)
        assert is_qk(Q_R, out_adj, R_rem)
        Q_lifted = reverse_lift(Q_star, Q_R, out_adj)
        assert is_qk(Q_lifted, out_adj)
        cov_R = len(closed_out_nbr(Q_R, out_adj, R_rem))
        cov_full = len(closed_out_nbr(Q_lifted, out_adj))
        print(
            f"  m={m}: n={n}, d={d}, |A_0|={len(A0)} ({len(A0)/n:.3f}n), "
            f"|R|={len(R_rem)}, |N^+_R[Q_R]|={cov_R}, |N^+_D[Q_lifted]|={cov_full} ({cov_full/n:.3f}n)"
        )
        assert cov_full >= 0.75 * n


def test_D_collapse_iter():
    print("\n=== 3. Exact d-Regular Oriented D_collapse^{iter}(p, s=6) Audit ===")
    for p in [2, 3]:
        s = 6
        n, d, t, m, b, out_adj, Q_layers, Y_layers = make_D_collapse_iter(p, s=s)
        in_adj, _, _ = verify_digraph_basic(n, out_adj, require_oriented=True, require_regular_d=d)
        print(
            f"  p={p}, s={s}, m={m}, t={t}, b={b}, n={n}, d={d} (n^(2/3)={n**(2/3):.1f}): "
            f"EXACT {d}-REGULAR ORIENTED VERIFIED!"
        )

        rem = set(range(n))
        for i in range(t):
            Qi = Q_layers[i]
            assert Qi.issubset(rem)
            assert is_qk(Qi, out_adj, rem), f"Q_{i} is NOT a QK of D_{i}!"
            Ai = closed_out_nbr(Qi, out_adj, rem)
            assert Ai == Qi | Y_layers[i], f"A_{i} mismatch!"

            in_Qi = set(Qi)
            for q in Qi:
                in_Qi |= (in_adj[q] & rem)
            W_i = rem - (Ai | in_Qi)
            assert len(W_i) == 0, f"W_{i} not empty! len={len(W_i)}"

            if i in (0, t // 4, t // 2 - 1):
                def ball_sz(w):
                    in1 = in_adj[w] & rem
                    ball = {w} | in1
                    for u in in1:
                        ball |= (in_adj[u] & rem)
                    return len(ball)
                max_Qi = max(ball_sz(q) for q in Qi)
                min_Q_later = min(ball_sz(q) for j in range(i + 1, t) for q in Q_layers[j]) if i + 1 < t else -1
                # Sample/check Y_{i..t//2}
                Y_check = [y for j in range(i, t // 2) for y in Y_layers[j]]
                min_Y_early = min(ball_sz(y) for y in (Y_check if p == 2 else Y_check[::10])) if Y_check else -1
                print(
                    f"    Step i={i}: |V(D_i)|={len(rem)}, |A_i|={len(Ai)} ({len(Ai)/(n**(2/3)):.2f} n^(2/3)), "
                    f"|W_i|=0, max|N^{{--}}[Q_i]|={max_Qi} ({max_Qi/d:.2f}d), "
                    f"min|N^{{--}}[Q_{{>i}}]|={min_Q_later} ({min_Q_later/len(rem):.3f}|D_i|), "
                    f"min|N^{{--}}[Y_{{i..t/2}}]|={min_Y_early} ({min_Y_early/len(rem):.3f}|D_i|)"
                )
            rem = rem - Ai

        assert len(rem) == 0, "Graph not emptied after t layers!"

        # Reverse-Lift Q_{t-1} all the way back to D_0!
        Q_cur = set(Q_layers[t - 1])
        for i in range(t - 2, -1, -1):
            Q_cur = reverse_lift(Q_layers[i], Q_cur, out_adj)
        assert Q_cur == Q_layers[t - 1], f"Expected Q^(0) == Q_{{t-1}}, got size {len(Q_cur)}"
        assert is_qk(Q_cur, out_adj)
        cov_lifted = len(closed_out_nbr(Q_cur, out_adj))
        print(
            f"    Reverse-Lift from Q_{{t-1}}: Q^(0) = Q_{{t-1}} (|Q^(0)|={len(Q_cur)}), "
            f"|N^+_D[Q^(0)]| = {cov_lifted} = {cov_lifted / (n**(2/3)):.3f} n^(2/3) ({cov_lifted/n:.3f} n)!"
        )

        # Verify true r_V(D) = Omega(n) by picking a QK seeded from Y_{t-1} (1 vertex per super-column)
        Y_last = sorted(Y_layers[t - 1])
        Q_seed = {Y_last[r * s * b] for r in range(p)}
        assert is_independent(Q_seed, out_adj)
        # Extend Q_seed WITHOUT removing any vertex of Q_seed:
        # Take W_seed = V \ N^{pm}[Q_seed] and check if Q_seed U greedy_qk(W_seed) is a QK,
        # or simply run greedy_qk on V \ N^{++}[Q_seed] avoiding N^{pm}[Q_seed]!
        n_out_seed = closed_out_nbr(Q_seed, out_adj)
        n_in_seed = set(Q_seed)
        for q in Q_seed:
            n_in_seed |= in_adj[q]
        W_seed = set(range(n)) - (n_out_seed | n_in_seed)
        # Add greedy_qk on W_seed to Q_seed (always independent; check 2-domination!)
        Q_big = set(Q_seed) | greedy_qk(out_adj, W_seed)
        # If any vertices in n_in_seed \ Q_seed are not 2-dominated by Q_big, verify:
        assert is_qk(Q_big, out_adj)
        cov_big = len(closed_out_nbr(Q_big, out_adj))
        print(
            f"    True large QK (Y-seeded): |Q_big|={len(Q_big)}, "
            f"|N^+_D[Q_big]| = {cov_big} ({cov_big/n:.3f} n)!"
        )
        assert cov_big >= 0.20 * n


if __name__ == "__main__":
    test_random_reverse_lifting()
    test_D_collapse_rescue()
    test_D_collapse_iter()
    print("\nALL CHECKS PASSED.")
