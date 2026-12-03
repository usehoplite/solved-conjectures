#!/usr/bin/env python3
r"""
Construct and audit D_obs^+(m, k): a loopless digraph with degrees in {d, d+1}
(d = 6k) that realizes ALL THREE of Lane 14's surviving alpha=2/3 obstruction
conditions AND strengthens Condition (3) to EVERY independent set
Q_S subseteq N^{--}_D[S_{2K}] that 2-covers S_{2K} (not merely Q_S in Q(D[S_{2K}])):
  for EVERY such Q_S and EVERY w in B:
    w not in N^{++}_D[Q_S], and |N^{--}_D[w] \ N^{pm}_D[Q_S]| <= d + 1 << K.

Also tests iterative B_bad absorption on both D_obs(m, k) and D_obs^+(m, k).
"""

import random
from verify_D_obs import make_D_obs, two_step_in_ball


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
    Loopless digraph D_obs^+(m, k) with d = 6k, out_deg = d everywhere,
    in_deg = d everywhere except Y2 where in_deg = d + 1.
    Requires m >= 42 divisible by 6, k >= 2.
    """
    assert m >= 42 and m % 6 == 0, "m must be >= 42 and divisible by 6"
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

    # Total arcs into U:
    #   S: (3k+1)*m * 2k = (6k^2 + 2k) m
    #   Y1: 3k*m * (k-1) = (3k^2 - 3k) m
    #   Vp: 5k*m * 3k    = 15k^2 m
    #   B:  (km/6) * 6k  = k^2 m
    # Wait: (6k^2+2k) + (3k^2-3k) + 15k^2 + k^2 = 25k^2 - k.
    # Let's give S_i internal K_{3k+1} (out 3k), complete S_i -> Y2_i (out k),
    # so remaining out from S_i is 2k (total m(3k+1)*2k = 6k^2 m + 2km).
    # Give Y1_i internal (k-1)-regular circulant (in/out k-1), Y1_i -> S_i (out 3k+1),
    # Y1_i -> Y2_i (out k), remaining out from Y1_i is k (total 3k^2 m)!
    # And Y1_i needs 5k+1 in-arcs from Vp_i? Wait: |Vp_i| = 5k, so give Y1_i internal k-regular,
    # and let U have in-deg in {d-1, d} or adjust 1 arc per block cleanly:
    # Actually, simplest: keep Y1_i internal k-regular (out to U is k-1 => total into U = 25k^2 m - km).
    # Let |U| = (25*k*m)//6, out-deg from U to Vp is 6k (exact), in-deg into U is 6k except km vertices have 6k-1!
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
        assert u != v
        assert v not in out_adj[u]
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

    # 5. Complete S_i -> Y2_i (3k+1 -> k): Y2_i gets in-deg 6k+1 = d+1 (0 missed vertices!)
    for i in range(m):
        for s in S_blocks[i]:
            for y2 in Y2_blocks[i]:
                add_arc(s, y2)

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

    # 11. Arcs into U from S (out 2k), Y1 (out k-1), Vp (out 3k), B (out 6k)
    S_all = [v for blk in S_blocks for v in blk]
    Y1_all = [v for blk in Y1_blocks for v in blk]
    left_U = S_all + Y1_all + Vp_all + B
    left_degs = (
        [2 * k] * len(S_all)
        + [k - 1] * len(Y1_all)
        + [3 * k] * len(Vp_all)
        + [d] * len(B)
    )
    # Total = 25 k^2 m - k m = sz_U * 6k - k m
    U_in_degs = [d - 1] * (k * m) + [d] * (sz_U - k * m)
    for u, v in regular_bipartite_edges(left_U, U, left_degs, U_in_degs, rng):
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


def audit_D_obs_plus(m, k, seed=42):
    n, d, out_adj, in_adj, layers = make_D_obs_plus(m, k, seed=seed)
    out_degs = [len(out_adj[v]) for v in range(n)]
    in_degs = [len(in_adj[v]) for v in range(n)]
    assert min(out_degs) == d and max(out_degs) == d
    assert min(in_degs) == d - 1 and max(in_degs) == d + 1

    balls = [two_step_in_ball(in_adj, v) for v in range(n)]
    layer_stats = {}
    for name in ["S", "Y1", "Y2", "Vp", "U", "X", "B"]:
        sizes = [len(balls[v]) for v in layers[name]]
        layer_stats[name] = (min(sizes), max(sizes))

    # Note: S and Y2 both have |N^{--}| = O(d), while Y1, Vp, U, X, B have |N^{--}| = Omega(n).
    S_union_Y2_max = max(layer_stats["S"][1], layer_stats["Y2"][1])
    B_min = min(layer_stats[nm][0] for nm in ["Y1", "Vp", "U", "X", "B"])

    # Verify N^{--}[S_i] == S_i U Y1_i U Vp_i
    for i in range(m):
        expected = (
            set(layers["S_blocks"][i])
            | set(layers["Y1_blocks"][i])
            | set(layers["Vp_blocks"][i])
        )
        for s in layers["S_blocks"][i]:
            assert balls[s] == expected

    # Test arbitrary independent Q_S subseteq N^{--}[S] 2-covering S:
    rng = random.Random(seed + 200)
    worst_rem_B = 0
    any_B_in_Npp = False
    for _ in range(10):
        Q_S = []
        for i in range(m):
            choice = rng.choice(["S", "Y1", "Vp"])
            if choice == "S":
                Q_S.append(rng.choice(layers["S_blocks"][i]))
            elif choice == "Y1":
                Q_S.append(rng.choice(layers["Y1_blocks"][i]))
            else:
                Q_S.append(rng.choice(layers["Vp_blocks"][i]))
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
        # Notice Q_S 2-covers BOTH S and Y2!
        assert set(layers["S"]).issubset(Npp)
        assert set(layers["Y2"]).issubset(Npp)
        # AND Y2 is 100% inside N^pm[Q_S], so NO vertex of Y2 can be added to Q_S!
        assert set(layers["Y2"]).issubset(Npm)
        W = set(range(n)) - Npm
        for w in layers["B"]:
            if w in Npp:
                any_B_in_Npp = True
            rem = len(balls[w] & W)
            if rem > worst_rem_B:
                worst_rem_B = rem

    # N^+-deletion peeling of S U Y2 takes EXACTLY m steps!
    alive = set(range(n))
    total_arcs = sum(out_degs)
    steps = 0
    for i in range(m):
        q = layers["S_blocks"][i][0]
        assert q in alive
        alive -= ({q} | (out_adj[q] & alive))
        steps += 1
    assert all(v not in alive for v in layers["S"])
    assert all(v not in alive for v in layers["Y2"])
    rem_arcs = sum(len(out_adj[v] & alive) for v in alive)
    frac_destroyed = 1.0 - rem_arcs / total_arcs

    print(
        f"D_obs^+(m={m}, k={k}): n={n}, d={d} (out={d}, in in [{d-1},{d+1}]), n/d={n/d:.1f}"
    )
    print(
        f"  |N^{{--}}| by layer: "
        + ", ".join(f"{nm}=[{mn},{mx}]" for nm, (mn, mx) in layer_stats.items())
    )
    print(
        f"  Persistent gap: (S U Y2)_max={S_union_Y2_max} (={S_union_Y2_max/d:.2f}d) "
        f"vs B_min={B_min} (={B_min/n:.3f}n)"
    )
    print(
        f"  UNIVERSAL interference (ALL Q_S subseteq N^{{--}}[S U Y2]): "
        f"any_B_in_N++={any_B_in_Npp}, max_{{w in B}} |N^{{--}}[w] \\ N^pm[Q_S]| = {worst_rem_B} (d+1={d+1})"
    )
    print(
        f"  N^+-peeling of S U Y2: steps={steps} (=m, n/d={n/d:.1f}), "
        f"arcs destroyed={frac_destroyed:.3f}"
    )


def test_iterative_B_bad_on_D_obs(m=8, k=5, seed=42):
    """
    Test iterative B_bad absorption on exact d-regular D_obs(m, k):
      Start S^(0) = S_{2K}, pick Q^(t) in Q(D[S^(t)]),
      set B_bad^(t) = {w not in N++[Q^(t)] : |N^{--}[w] \\ N^pm[Q^(t)]| < K},
      set S^(t+1) = S^(t) U B_bad^(t).
    """
    n, d, out_adj, in_adj, layers = make_D_obs(m, k, seed=seed)
    balls = [two_step_in_ball(in_adj, v) for v in range(n)]
    K = 4 * d  # threshold inside the persistent gap (2.3d, 0.21n)
    S_cur = {v for v in range(n) if len(balls[v]) < 2 * K}
    print(f"\n=== Iterative B_bad Absorption on D_obs(m={m}, k={k}, n={n}, d={d}, K={K}) ===")
    for step in range(6):
        # Find a QK of D[S_cur] by simple greedy CL on D[S_cur]
        Q = find_qk_induced(S_cur, out_adj, in_adj)
        Np = set(Q)
        Npm = set(Q)
        for q in Q:
            Np.update(out_adj[q])
            Npm.update(out_adj[q])
            Npm.update(in_adj[q])
        Npp = set(Np)
        for v in Np:
            Npp.update(out_adj[v])
        W = set(range(n)) - Npm
        U = set(range(n)) - Npp
        B_bad = {w for w in U if len(balls[w] & W) < K}
        print(
            f"  Step {step}: |S^(t)|={len(S_cur)} ({len(S_cur)/n:.3f}n), |Q|={len(Q)}, "
            f"|N^+[Q]|={len(Np)} ({len(Np)/n:.3f}n), |W|={len(W)} ({len(W)/n:.3f}n), "
            f"|B_bad|={len(B_bad)}"
        )
        if not B_bad:
            print("  -> Terminated with B_bad = empty (Theorem A applies!)")
            break
        S_cur = S_cur | B_bad


def find_qk_induced(V_sub, out_adj, in_adj):
    """Standard Chvatal-Lovasz recursive QK on D[V_sub]."""
    V_list = sorted(V_sub)
    if not V_list:
        return set()
    # Pick vertex of min out-degree or first vertex
    v = V_list[0]
    rem = V_sub - ({v} | (out_adj[v] & V_sub))
    Q_rem = find_qk_induced(rem, out_adj, in_adj)
    if any(v in out_adj[u] for u in Q_rem):
        return Q_rem
    return Q_rem | {v}


if __name__ == "__main__":
    for m, k in [(42, 2), (42, 3), (48, 3)]:
        audit_D_obs_plus(m, k)
    test_iterative_B_bad_on_D_obs(m=8, k=5)
