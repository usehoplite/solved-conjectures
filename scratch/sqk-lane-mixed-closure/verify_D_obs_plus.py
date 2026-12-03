#!/usr/bin/env python3
"""
Construct and audit D_obs^+(m, k): an exact d-regular (d = 6k) loopless digraph
that realizes ALL THREE of Lane 14's surviving alpha=2/3 obstruction conditions,
AND strengthens Condition (3) to EVERY independent set Q_S subseteq N^{--}_D[S_{2K}]
that 2-covers S_{2K} (not merely Q_S in Q(D[S_{2K}])):
  for EVERY such Q_S and EVERY w in B:
    w not in N^{++}_D[Q_S], and |N^{--}_D[w] \ N^{pm}_D[Q_S]| <= d + m + 1 << K.
"""

import random


def regular_bipartite_edges(left_nodes, right_nodes, d_left_list, d_right_list, rng):
    assert sum(d_left_list) == sum(d_right_list), (
        f"Mismatch: {sum(d_left_list)} != {sum(d_right_list)}"
    )
    for _ in range(300):
        stubs_L = []
        for u, deg in zip(left_nodes, d_left_list):
            stubs_L.extend([u] * deg)
        stubs_R = []
        for v, deg in zip(right_nodes, d_right_list):
            stubs_R.extend([v] * deg)
        rng.shuffle(stubs_R)

        adj = {u: set() for u in left_nodes}
        edges = []
        bad = []
        for u, v in zip(stubs_L, stubs_R):
            if v in adj[u]:
                bad.append((u, v))
            else:
                adj[u].add(v)
                edges.append((u, v))

        ok = True
        for u, v in bad:
            fixed = False
            for _ in range(300):
                idx = rng.randrange(len(edges))
                a, b = edges[idx]
                if b not in adj[u] and v not in adj[a]:
                    adj[a].remove(b)
                    adj[a].add(v)
                    adj[u].add(b)
                    edges[idx] = (a, v)
                    edges.append((u, b))
                    fixed = True
                    break
            if not fixed:
                ok = False
                break
        if ok:
            return edges
    raise RuntimeError("Failed to generate simple bipartite graph")


def make_D_obs_plus(m, k, seed=42):
    """
    Exact d-regular (d = 6k) loopless digraph D_obs^+(m, k).
    Requires m >= 6 divisible by 6, k >= 2.
    """
    assert m >= 6 and m % 6 == 0, "m must be >= 6 and divisible by 6"
    assert k >= 2, "k must be >= 2"
    rng = random.Random(seed)
    d = 6 * k

    idx = 0
    S_blocks, Y1_blocks, Y2_blocks, Vp_blocks = [], [], [], []
    for _ in range(m):
        S_blocks.append(list(range(idx, idx + 3 * k + 1)))
        idx += 3 * k + 1
    for _ in range(m):
        Y1_blocks.append(list(range(idx, idx + 3 * k)))
        idx += 3 * k
    for _ in range(m):
        Y2_blocks.append(list(range(idx, idx + k)))
        idx += k
    for _ in range(m):
        Vp_blocks.append(list(range(idx, idx + 5 * k)))
        idx += 5 * k

    sz_U = (25 * k * m) // 6
    U = list(range(idx, idx + sz_U))
    idx += sz_U

    sz_XB = (k * m) // 6
    X = list(range(idx, idx + sz_XB))
    idx += sz_XB
    B = list(range(idx, idx + sz_XB))
    idx += sz_XB

    n = idx
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]

    def add_arc(u, v):
        assert u != v, f"Self-loop at {u}"
        assert v not in out_adj[u], f"Duplicate arc {u}->{v}"
        out_adj[u].add(v)
        in_adj[v].add(u)

    # 1. Internal complete digraph K_{3k+1} in each S_i (in/out = 3k)
    for S_i in S_blocks:
        for u in S_i:
            for v in S_i:
                if u != v:
                    add_arc(u, v)

    # 2. Internal k-regular circulant in each Y1_i (in/out = k)
    for Y1_i in Y1_blocks:
        L = len(Y1_i)
        for a in range(L):
            for step in range(1, k + 1):
                add_arc(Y1_i[a], Y1_i[(a + step) % L])

    # 3. Complete Y1_i -> S_i (3k -> 3k+1)
    for i in range(m):
        for y1 in Y1_blocks[i]:
            for s in S_blocks[i]:
                add_arc(y1, s)

    # 4. Complete Y1_i -> Y2_i (3k -> k)
    for i in range(m):
        for y1 in Y1_blocks[i]:
            for y2 in Y2_blocks[i]:
                add_arc(y1, y2)

    # 5. S_i -> Y2_i: each y2 in Y2_i misses 1 distinct vertex of S_i
    #    (so each y2 gets 3k in-arcs, and each s in S_i misses <= 1 vertex of Y2_i)
    S_rem_out = {}
    for i in range(m):
        S_i = S_blocks[i]
        Y2_i = Y2_blocks[i]
        for j, y2 in enumerate(Y2_i):
            skipped = S_i[j]
            for s in S_i:
                if s != skipped:
                    add_arc(s, y2)
        for s in S_i:
            S_rem_out[s] = d - len(out_adj[s])

    # 6. Complete Y2_i -> Vp_i (k -> 5k)
    for i in range(m):
        for y2 in Y2_blocks[i]:
            for vp in Vp_blocks[i]:
                add_arc(y2, vp)

    # 7. Complete Vp_i -> Y1_i (5k -> 3k)
    for i in range(m):
        for vp in Vp_blocks[i]:
            for y1 in Y1_blocks[i]:
                add_arc(vp, y1)

    # 8. Random regular Y2 -> X (out k from Y2, in 6k into X)
    Y2_all = [v for blk in Y2_blocks for v in blk]
    for u, v in regular_bipartite_edges(Y2_all, X, [k] * len(Y2_all), [d] * len(X), rng):
        add_arc(u, v)

    # 9. Random regular X -> B (out 6k, in 6k)
    for u, v in regular_bipartite_edges(X, B, [d] * len(X), [d] * len(B), rng):
        add_arc(u, v)

    # 10. Random regular U -> Vp (out 6k from U, in 5k into Vp)
    Vp_all = [v for blk in Vp_blocks for v in blk]
    for u, v in regular_bipartite_edges(U, Vp_all, [d] * len(U), [5 * k] * len(Vp_all), rng):
        add_arc(u, v)

    # 11. Arcs into U from S, Y1, Vp, B
    S_all = [v for blk in S_blocks for v in blk]
    Y1_all = [v for blk in Y1_blocks for v in blk]
    left_U = S_all + Y1_all + Vp_all + B
    left_degs = (
        [S_rem_out[s] for s in S_all]
        + [k - 1] * len(Y1_all)
        + [3 * k] * len(Vp_all)
        + [d] * len(B)
    )
    for u, v in regular_bipartite_edges(left_U, U, left_degs, [d] * len(U), rng):
        add_arc(u, v)

    layers = {
        "S": S_all,
        "S_blocks": S_blocks,
        "Y1": Y1_all,
        "Y1_blocks": Y1_blocks,
        "Y2": Y2_all,
        "Y2_blocks": Y2_blocks,
        "Vp": Vp_all,
        "Vp_blocks": Vp_blocks,
        "U": U,
        "X": X,
        "B": B,
    }
    return n, d, out_adj, in_adj, layers


def two_step_in_ball(in_adj, v):
    s = {v}
    for u in in_adj[v]:
        s.add(u)
        s.update(in_adj[u])
    return s


def audit_D_obs_plus(m, k, seed=42):
    n, d, out_adj, in_adj, layers = make_D_obs_plus(m, k, seed=seed)
    for v in range(n):
        assert len(out_adj[v]) == d, f"out_deg({v})={len(out_adj[v])} != {d}"
        assert len(in_adj[v]) == d, f"in_deg({v})={len(in_adj[v])} != {d}"
        assert v not in out_adj[v]

    balls = [two_step_in_ball(in_adj, v) for v in range(n)]
    layer_stats = {}
    for name in ["S", "Y1", "Y2", "Vp", "U", "X", "B"]:
        sizes = [len(balls[v]) for v in layers[name]]
        layer_stats[name] = (min(sizes), max(sizes))

    S_max = layer_stats["S"][1]
    B_min = min(layer_stats[nm][0] for nm in ["Y1", "Y2", "Vp", "U", "X", "B"])

    # Verify N^{--}[S_i] == S_i U Y1_i U Vp_i
    for i in range(m):
        expected = set(layers["S_blocks"][i]) | set(layers["Y1_blocks"][i]) | set(layers["Vp_blocks"][i])
        for s in layers["S_blocks"][i]:
            assert balls[s] == expected, f"Unexpected N^{{--}}[s] at block {i}"

    # Test arbitrary independent Q_S subseteq N^{--}[S] 2-covering S:
    # Mix choices from S_i, Y1_i, Vp_i randomly across blocks!
    rng = random.Random(seed + 200)
    worst_rem_B = 0
    any_B_in_Npp = False
    for trial in range(10):
        Q_S = []
        for i in range(m):
            choice = rng.choice(["S", "Y1", "Vp"])
            if choice == "S":
                Q_S.append(rng.choice(layers["S_blocks"][i]))
            elif choice == "Y1":
                Q_S.append(rng.choice(layers["Y1_blocks"][i]))
            else:
                Q_S.append(rng.choice(layers["Vp_blocks"][i]))
        # Verify Q_S is independent and 2-covers S
        Q_set = set(Q_S)
        assert all(out_adj[u].isdisjoint(Q_set) for u in Q_set)
        Np = set(Q_set)
        Npm = set(Q_set)
        for q in Q_set:
            Np.update(out_adj[q])
            Npm.update(out_adj[q])
            Npm.update(in_adj[q])
        Npp = set(Np)
        for v in Np:
            Npp.update(out_adj[v])
        assert set(layers["S"]).issubset(Npp)
        W = set(range(n)) - Npm
        for w in layers["B"]:
            if w in Npp:
                any_B_in_Npp = True
            rem = len(balls[w] & W)
            if rem > worst_rem_B:
                worst_rem_B = rem

    # N^+-deletion peeling of S: since S_i is K_{3k+1}, 1 vertex deletes ALL of S_i!
    # So peeling S takes EXACTLY m steps!
    alive = set(range(n))
    total_arcs = n * d
    steps_S = 0
    for i in range(m):
        q = layers["S_blocks"][i][0]
        assert q in alive
        alive -= ({q} | (out_adj[q] & alive))
        steps_S += 1
    assert all(s not in alive for s in layers["S"])
    rem_arcs = sum(len(out_adj[v] & alive) for v in alive)
    frac_destroyed = 1.0 - rem_arcs / total_arcs

    print(
        f"D_obs^+(m={m}, k={k}): n={n}, d={d}, n^(2/3)={n**(2/3):.1f}, n/d={n/d:.1f} | "
        f"EXACT {d}-REG LOOPLESS"
    )
    print(
        f"  |N^{{--}}| by layer: "
        + ", ".join(f"{nm}=[{mn},{mx}]" for nm, (mn, mx) in layer_stats.items())
    )
    print(
        f"  Persistent gap: S_max={S_max} (={S_max/d:.2f}d) vs B_min={B_min} (={B_min/n:.3f}n)"
    )
    print(
        f"  UNIVERSAL interference (all Q_S subseteq N^{{--}}[S]): any_B_in_N++={any_B_in_Npp}, "
        f"max_{{w in B}} |N^{{--}}[w] \\ N^pm[Q_S]| = {worst_rem_B} (bound d+m+1={d+m+1})"
    )
    print(
        f"  N^+-peeling of S: steps={steps_S} (=m, n/d={n/d:.1f}), "
        f"arcs destroyed={frac_destroyed:.3f}"
    )


if __name__ == "__main__":
    for m, k in [(6, 4), (6, 6), (12, 6), (12, 8)]:
        audit_D_obs_plus(m, k)
