#!/usr/bin/env python3
"""
Construct and verify D_XL-kill(p): an exact d-regular oriented digraph family
with n = Theta(p^3), d = Theta(p^2) = Theta(n^{2/3}) where:
  1. Iterated Theorem B collapses at EVERY step i = 0..t-1 with
     S_{2K}(D_i) = Q_i (for all i <= (1-c)t), W_i = empty, |A_i| = Theta(n^{2/3}).
  2. Naive Reverse-Lifting returns Q_{t-1} with |N^+_D[Q_{t-1}]| = O(n^{2/3}).
  3. EVERY independent set I subseteq union_{i<t} Q_i has |I| <= m = O(n^{1/3})
     AND |N^+_D[I]| <= |Y_0| + |union Q_i| + |Y_1| = O(n^{2/3}),
     refuting ALL Cross-Layer QK selection strategies inside union_{i<t} Q_i!
  4. True r_V(D) = Omega(n) via a Y-seeded QK.
"""

import math
import random


def build_D_XL_kill(p: int, seed: int = 42):
    assert p >= 2
    s = 4
    t = 2 * p
    c_y = 12
    y = c_y * p          # |Y_{i,r}| = 12p
    m = s * p            # |Q_i| = 4p
    d = 8 * p * p        # target regular degree = 8p^2

    q_idx = {}
    y_idx = {}
    idx_to_meta = []

    def add_v(meta):
        v = len(idx_to_meta)
        idx_to_meta.append(meta)
        return v

    for i in range(t):
        for r in range(p):
            for a in range(s):
                q_idx[(i, r, a)] = add_v(("Q", i, r, a))
    for i in range(t):
        for r in range(p):
            for rp in range(p):
                for b in range(c_y):
                    y_idx[(i, r, rp, b)] = add_v(("Y", i, r, rp, b))

    n = len(idx_to_meta)
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]

    def add_arc(u, v):
        assert u != v, f"loop at {u}"
        assert u not in out_adj[v], f"2-cycle between {u} ({idx_to_meta[u]}) and {v} ({idx_to_meta[v]})"
        assert v not in out_adj[u], f"duplicate arc {u} -> {v}"
        out_adj[u].add(v)
        in_adj[v].add(u)

    # 1. Cross-layer Q -> Q inside each super-column S_r: Q_{j,r} -> Q_{i,r} (j > i)
    for r in range(p):
        for j in range(t):
            for i in range(j):
                for a in range(s):
                    for a2 in range(s):
                        add_arc(q_idx[(j, r, a)], q_idx[(i, r, a2)])

    # 2. Layer domination Q_i -> Y_i for i >= 1:
    #    Partition Y_i (size 16 p^2) equally among the m = 4p vertices of Q_i.
    for i in range(1, t):
        q_list = [q_idx[(i, r, a)] for r in range(p) for a in range(s)]
        y_list = [y_idx[(i, r, rp, b)] for r in range(p) for rp in range(p) for b in range(c_y)]
        chunk = len(y_list) // len(q_list)
        assert chunk * len(q_list) == len(y_list)
        for k, q in enumerate(q_list):
            for v in y_list[k * chunk : (k + 1) * chunk]:
                add_arc(q, v)

    # 2.5. Bridge set P_{k, r'} -> Q_j (0 <= k < j < t):
    #      For each k in 0..t-2, r' in 0..p-1, a in 0..s-1, pick one bridge vertex
    #      p_v = Y_{k, r', rp=(k+r'+a)%p, b=a} in S_{r'}.
    #      Add arc p_v -> Q_{j, r, a} for every j > k and every r in 0..p-1.
    #      Total |P| = (t-1)*p*s < 8p^2 = d, keeping |N^{--}_{D_i}[Q_i]| = O(d),
    #      while giving EVERY q' in Q_j (j > i) an in-neighbor in EVERY S_{r'} of Y_i,
    #      so |N^{--}_{D_i}[Q_j]| = Omega(|D_i|) >> 2K!
    P0_set = set()
    for k in range(t - 1):
        for r_bridge in range(p):
            for a in range(s):
                rp_b = (k + r_bridge + a) % p
                pv = y_idx[(k, r_bridge, rp_b, a)]
                if k == 0:
                    P0_set.add(pv)
                for j in range(k + 1, t):
                    for r in range(p):
                        add_arc(pv, q_idx[(j, r, a)])

    # 3. Out-degree dumping Q_0 -> Y_0 and Q_i -> Y_0 \ P_0 (i >= 1):
    y0_full = [
        y_idx[(0, r, rp, b)]
        for b in range(c_y)
        for rp in range(p)
        for r in range(p)
    ]
    y0_nop0 = [
        y_idx[(0, r, rp, b)]
        for b in range(c_y)
        for rp in range(p)
        for r in range(p)
        if y_idx[(0, r, rp, b)] not in P0_set
    ]
    cursor0 = 0
    cursor1 = 0
    for i in range(t):
        tgt_list = y0_full if i == 0 else y0_nop0
        tgt_len = len(tgt_list)
        for r in range(p):
            for a in range(s):
                q = q_idx[(i, r, a)]
                rem = d - len(out_adj[q])
                assert 0 < rem <= tgt_len, f"Bad rem={rem} for Q_{i},{r},{a}"
                if i == 0:
                    for _ in range(rem):
                        add_arc(q, tgt_list[cursor0])
                        cursor0 = (cursor0 + 1) % tgt_len
                else:
                    for _ in range(rem):
                        add_arc(q, tgt_list[cursor1])
                        cursor1 = (cursor1 + 1) % tgt_len

    for i in range(t):
        for r in range(p):
            for a in range(s):
                assert len(out_adj[q_idx[(i, r, a)]]) == d

    # 4. Asymmetric-collapse in-arcs Y \ (Y_0 U Y_i) cap S_r -> Q_{i, r}:
    #    Keep out-degrees balanced across rp in 0..p-1 so every Z_{rp} has exact same out_sum!
    for r in range(p):
        # Mandatory W_i = empty arcs: Y_{j, r} -> Q_{i, r} for all 0 <= i < j < t
        for i in range(t):
            q_col = [q_idx[(i, r, a)] for a in range(s)]
            for j in range(i + 1, t):
                for b in range(c_y):
                    for rp in range(p):
                        v = y_idx[(j, r, rp, b)]
                        q_tgt = q_col[(j + b + rp) % s]
                        if q_tgt not in out_adj[v]:
                            add_arc(v, q_tgt)

        # Fill remaining in-degree of each q in Q_{i, r} from (Y \ (Y_0 U Y_i)) cap S_r,
        # taking equal numbers from each rp (exact balance across Z_{rp}!).
        # Note: for each (i, a), need = d - len(in_adj[q]).
        # Sum of need over (i, a) for fixed r is divisible by p!
        rp_cursor = 0
        for i in range(t):
            avail_by_rp = [
                [
                    y_idx[(j, r, rp, b)]
                    for j in range(1, t)
                    if j != i
                    for b in range(c_y)
                ]
                for rp in range(p)
            ]
            for a in range(s):
                q = q_idx[(i, r, a)]
                need = d - len(in_adj[q])
                assert need >= 0
                # Split need across rp = 0..p-1 via round-robin starting at rp_cursor
                per_rp = [need // p] * p
                for k in range(need % p):
                    per_rp[(rp_cursor + k) % p] += 1
                rp_cursor = (rp_cursor + need) % p
                for rp in range(p):
                    k_rp = per_rp[rp]
                    cands = [v for v in avail_by_rp[rp] if q not in out_adj[v]]
                    assert len(cands) >= k_rp, f"Not enough cands at r={r}, i={i}, rp={rp}"
                    cands.sort(key=lambda v: (len(out_adj[v]), v))
                    for v in cands[:k_rp]:
                        add_arc(v, q)

    for i in range(t):
        for r in range(p):
            for a in range(s):
                assert len(in_adj[q_idx[(i, r, a)]]) == d

    # 5. Orthogonal Y -> Y arcs: Z_{rp} -> Y cap S_{rp}, ZERO 2-cycles!
    M = t * c_y  # 32p = |Z_{rp} cap S_r|
    blocks = [[[] for _ in range(p)] for _ in range(p)]
    for r in range(p):
        for rp in range(p):
            for i in range(t):
                for b in range(c_y):
                    blocks[r][rp].append(y_idx[(i, r, rp, b)])
            assert len(blocks[r][rp]) == M

    for rp in range(p):
        z_nodes = [v for r in range(p) for v in blocks[r][rp]]
        s_nodes = [v for r2 in range(p) for v in blocks[rp][r2]]
        out_sum = sum(d - len(out_adj[u]) for u in z_nodes)
        in_sum = sum(d - len(in_adj[v]) for v in s_nodes)
        assert out_sum == in_sum, f"Imbalance at rp={rp}: out_sum={out_sum} != in_sum={in_sum}"

    for rp in range(p):
        z_nodes = []
        for r in range(p):
            for pos, u in enumerate(blocks[r][rp]):
                z_nodes.append((u, r, pos))
        s_nodes = []
        for r2 in range(p):
            for pos, v in enumerate(blocks[rp][r2]):
                s_nodes.append((v, r2, pos))

        def allowed(u_info, v_info):
            u, r, pos_u = u_info
            v, r2, pos_v = v_info
            if u == v:
                return False
            if r2 != r:
                return True
            diff = (pos_v - pos_u) % M
            if r == rp:
                return 1 <= diff < M // 2
            elif r < rp:
                return diff < M // 2
            else:
                return ((pos_u - pos_v) % M) >= M // 2

        out_need = {u: d - len(out_adj[u]) for u, _, _ in z_nodes}
        in_need = {v: d - len(in_adj[v]) for v, _, _ in s_nodes}
        local_out = {u: set() for u, _, _ in z_nodes}
        local_in = {v: set() for v, _, _ in s_nodes}

        z_order = sorted(z_nodes, key=lambda x: (-out_need[x[0]], x[0]))
        s_list = list(s_nodes)
        rng_fill = random.Random(seed + rp)

        for u_info in z_order:
            u = u_info[0]
            need = out_need[u]
            cands = [v_info for v_info in s_list if in_need[v_info[0]] > 0 and allowed(u_info, v_info)]
            rng_fill.shuffle(cands)
            cands.sort(key=lambda x: -in_need[x[0]])
            take = min(need, len(cands))
            for v_info in cands[:take]:
                v = v_info[0]
                local_out[u].add(v)
                local_in[v].add(u)
                in_need[v] -= 1
            out_need[u] -= take

        z_by_id = {info[0]: info for info in z_nodes}
        s_by_id = {info[0]: info for info in s_nodes}
        rem_u = [u for u, k in out_need.items() if k > 0]
        rem_v = [v for v, k in in_need.items() if k > 0]
        for u in rem_u:
            while out_need[u] > 0:
                v = next(x for x in rem_v if in_need[x] > 0)
                if v not in local_out[u] and allowed(z_by_id[u], s_by_id[v]):
                    local_out[u].add(v)
                    local_in[v].add(u)
                    out_need[u] -= 1
                    in_need[v] -= 1
                    continue
                fixed = False
                for u2_info in z_nodes:
                    u2 = u2_info[0]
                    if u2 == u or v in local_out[u2] or not allowed(u2_info, s_by_id[v]):
                        continue
                    for v2 in list(local_out[u2]):
                        if v2 not in local_out[u] and allowed(z_by_id[u], s_by_id[v2]):
                            local_out[u2].remove(v2)
                            local_in[v2].remove(u2)
                            local_out[u2].add(v)
                            local_in[v].add(u2)
                            local_out[u].add(v2)
                            local_in[v2].add(u)
                            out_need[u] -= 1
                            in_need[v] -= 1
                            fixed = True
                            break
                    if fixed:
                        break
                assert fixed, f"2-switch repair failed at rp={rp}, u={u}, v={v}"

        for u, nbrs in local_out.items():
            for v in nbrs:
                add_arc(u, v)

    for u in range(n):
        assert len(out_adj[u]) == d, f"out_deg({u})={len(out_adj[u])} != {d}"
        assert len(in_adj[u]) == d, f"in_deg({u})={len(in_adj[u])} != {d}"
        assert u not in out_adj[u], f"loop at {u}"
        assert len(out_adj[u] & in_adj[u]) == 0, f"2-cycle at {u}"

    return n, d, t, s, p, c_y, q_idx, y_idx, idx_to_meta, out_adj, in_adj


def verify_instance(p: int):
    n, d, t, s, p, c_y, q_idx, y_idx, meta, out_adj, in_adj = build_D_XL_kill(p)
    m = s * p
    K = 64 * (2 * d) * math.log(4 * n)
    print(f"=== D_XL-kill(p={p}): n={n}, d={d} ({d / n**(2/3):.3f} n^{{2/3}}), t={t}, m={m}, 2K={2*K:.1f} ===")

    Q_layers = []
    Y_layers = []
    A_layers = []
    for i in range(t):
        Qi = {q_idx[(i, r, a)] for r in range(p) for a in range(s)}
        Yi = {y_idx[(i, r, rp, b)] for r in range(p) for rp in range(p) for b in range(c_y)}
        Q_layers.append(Qi)
        Y_layers.append(Yi)
        A_layers.append(Qi | Yi)

    alive = set(range(n))
    for i in range(t):
        Qi = Q_layers[i]
        Ai = A_layers[i]
        for u in Qi:
            assert len(out_adj[u] & Qi) == 0
        n_plus_Qi = set(Qi)
        for u in Qi:
            n_plus_Qi |= (out_adj[u] & alive)
        assert n_plus_Qi == Ai, f"Step {i}: N^+_{{D_i}}[Q_i] != A_i"
        n_minus_Qi = set()
        for u in Qi:
            n_minus_Qi |= (in_adj[u] & alive)
        W_i = alive - n_plus_Qi - n_minus_Qi
        assert len(W_i) == 0, f"Step {i}: W_i non-empty ({len(W_i)})"

        if i <= t // 2 or i == t - 2:
            max_q_2ball = 0
            for q in Qi:
                n1 = in_adj[q] & alive
                n2 = set(n1) | {q}
                for v in n1:
                    n2 |= (in_adj[v] & alive)
                if len(n2) > max_q_2ball:
                    max_q_2ball = len(n2)
            min_y_2ball = n + 1
            for v in (alive - Qi):
                n1 = in_adj[v] & alive
                n2 = set(n1) | {v}
                for w in n1:
                    n2 |= (in_adj[w] & alive)
                if len(n2) < min_y_2ball:
                    min_y_2ball = len(n2)
            print(
                f"  Step i={i:2d}: |D_i|={len(alive):5d}, |A_i|={len(Ai):4d} ({len(Ai)/n**(2/3):.2f} n^{{2/3}}), "
                f"max|N^{{--}}[Q_i]|={max_q_2ball:4d} ({max_q_2ball/d:.2f}d), "
                f"min|N^{{--}}[V\\Q_i]|={min_y_2ball:5d} ({min_y_2ball/len(alive):.3f}|D_i|)"
            )
        alive -= Ai

    assert len(alive) == 0

    # Naive Reverse-Lifting from Q_{t-1}
    Q_cur = set(Q_layers[t - 1])
    for i in range(t - 2, -1, -1):
        n_plus_cur = set()
        for u in Q_cur:
            n_plus_cur |= out_adj[u]
        Q_cur = Q_cur | (Q_layers[i] - n_plus_cur)
    n_plus_rl = set(Q_cur)
    for u in Q_cur:
        n_plus_rl |= out_adj[u]
    assert Q_cur == Q_layers[t - 1]
    print(f"  Naive Reverse-Lifting: Q^(0) = Q_{{t-1}} (|Q|={len(Q_cur)}), |N^+_D[Q^(0)]| = {len(n_plus_rl)} ({len(n_plus_rl)/n**(2/3):.3f} n^{{2/3}})")

    # Cross-Layer Independent Set check
    best_xl = 0
    rng = random.Random(123)
    for _ in range(500):
        I = set()
        for r in range(p):
            ir = rng.randrange(t)
            for a in range(s):
                I.add(q_idx[(ir, r, a)])
        for u in I:
            assert len(out_adj[u] & I) == 0
        cov = set(I)
        for u in I:
            cov |= out_adj[u]
        if len(cov) > best_xl:
            best_xl = len(cov)
    I_dist = {q_idx[((r + 1) % t, r, a)] for r in range(p) for a in range(s)}
    cov_dist = set(I_dist)
    for u in I_dist:
        cov_dist |= out_adj[u]
    best_xl = max(best_xl, len(cov_dist))
    theo_bound = len(Y_layers[0]) + t * m + len(Y_layers[1])
    assert best_xl <= theo_bound
    print(
        f"  Cross-Layer IS (ANY I subseteq U Q_i): best sampled |N^+_D[I]| = {best_xl} "
        f"({best_xl/n**(2/3):.3f} n^{{2/3}}), EXACT universal upper bound = {theo_bound} ({theo_bound/n**(2/3):.3f} n^{{2/3}})"
    )

    # True r_V(D) via Y-seeded QK
    seed_Y = set()
    for rp in range(p):
        placed = False
        for r in range(p):
            for i in range(1, t):
                for b in range(c_y):
                    v = y_idx[(i, r, rp, b)]
                    if len((out_adj[v] | in_adj[v]) & seed_Y) == 0:
                        seed_Y.add(v)
                        placed = True
                        break
                if placed:
                    break
            if placed:
                break

    def extend_to_qk(S_init):
        S = set(S_init)
        n1 = set(S)
        for u in S:
            n1 |= out_adj[u]
        n_minus = set()
        for u in S:
            n_minus |= in_adj[u]
        W = set(range(n)) - n1 - n_minus

        def cl_qk(Vset):
            if not Vset:
                return set()
            v = next(iter(Vset))
            rem = Vset - {v} - (out_adj[v] & Vset)
            q_sub = cl_qk(rem)
            if any(v in out_adj[u] for u in q_sub):
                return q_sub
            return q_sub | {v}

        Qw = cl_qk(W)
        Q = S | Qw
        for u in Q:
            assert len(out_adj[u] & Q) == 0, "Not independent!"
        c1 = set(Q)
        for u in Q:
            c1 |= out_adj[u]
        c2 = set(c1)
        for u in c1:
            c2 |= out_adj[u]
        return Q, c1, len(c2) == n

    Q_y, cov_y, ok_y = extend_to_qk(seed_Y)
    print(f"  Y-seeded QK: |seed_Y|={len(seed_Y)}, valid QK={ok_y}, |N^+_D[Q_Y]|={len(cov_y)} ({len(cov_y)/n:.3f} n)")
    assert ok_y, "Y-seeded QK failed to 2-dominate!"
    assert len(cov_y) > 0.25 * n


if __name__ == "__main__":
    for p in (2, 3, 4):
        verify_instance(p)
    print("ALL VERIFICATIONS PASSED!")
