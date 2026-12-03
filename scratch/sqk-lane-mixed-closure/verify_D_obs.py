#!/usr/bin/env python3
"""
Construct and audit D_obs(m, k): an exact d-regular (d = 4k) oriented digraph
realizing ALL THREE of Lane 14's surviving alpha=2/3 obstruction conditions:
  (1) Persistent partition B_K U S_K across K in (9/4 d + 1, c n),
  (2) Fast N^+-deletion peeling cascade destroying > |E|/2 arcs in O(m log k) = O_tilde(n/d) steps,
  (3) Mandatory total-neighborhood interference:
      for EVERY Q_S in Q(D[S_{2K}]), every w in B lies in B_{2K} \ N^{++}[Q_S]
      and satisfies |N^{--}_D[w] \ N^{pm}_D[Q_S]| = d + 1 << K.
"""

import random


def regular_bipartite_edges(left_nodes, right_nodes, d_left, d_right, rng, forbidden=None):
    nL = len(left_nodes)
    nR = len(right_nodes)
    assert nL * d_left == nR * d_right, f"Mismatch: {nL}*{d_left} != {nR}*{d_right}"
    if forbidden is None:
        forbidden = set()

    for attempt in range(200):
        stubs_L = []
        for u in left_nodes:
            stubs_L.extend([u] * d_left)
        stubs_R = []
        for v in right_nodes:
            stubs_R.extend([v] * d_right)
        rng.shuffle(stubs_R)

        adj = {u: set() for u in left_nodes}
        edges = []
        bad = []
        for u, v in zip(stubs_L, stubs_R):
            if v in adj[u] or (u, v) in forbidden:
                bad.append((u, v))
            else:
                adj[u].add(v)
                edges.append((u, v))

        ok = True
        for u, v in bad:
            fixed = False
            for _ in range(200):
                idx = rng.randrange(len(edges))
                a, b = edges[idx]
                if (
                    b not in adj[u]
                    and v not in adj[a]
                    and (u, b) not in forbidden
                    and (a, v) not in forbidden
                ):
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
    raise RuntimeError("Failed to generate simple regular bipartite graph")


def make_D_obs(m, k, seed=42):
    """
    Build exact d-regular (d = 4k) oriented graph D_obs(m, k).
    Requires m >= 4 divisible by 4, k >= 2.
    """
    assert m >= 4 and m % 4 == 0, "m must be >= 4 and divisible by 4"
    assert k >= 2, "k must be >= 2"
    rng = random.Random(seed)
    d = 4 * k

    idx = 0
    S_blocks = []
    for _ in range(m):
        S_blocks.append(list(range(idx, idx + 2 * k + 1)))
        idx += 2 * k + 1

    Y_blocks = []
    for _ in range(m):
        Y_blocks.append(list(range(idx, idx + 3 * k)))
        idx += 3 * k

    Vp_blocks = []
    for _ in range(m):
        Vp_blocks.append(list(range(idx, idx + 4 * k)))
        idx += 4 * k

    U = list(range(idx, idx + 4 * k * m))
    idx += 4 * k * m

    sz_XB = (3 * m * (2 * k - 1)) // 4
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
        assert u not in out_adj[v], f"2-cycle {u}<->{v}"
        out_adj[u].add(v)
        in_adj[v].add(u)

    # 1. Internal regular tournament in each S_i (size 2k+1, out-deg k, in-deg k)
    for S_i in S_blocks:
        L = len(S_i)
        for a in range(L):
            for step in range(1, k + 1):
                add_arc(S_i[a], S_i[(a + step) % L])

    # 2. Complete bipartite Y_i -> S_i (3k -> 2k+1)
    for i in range(m):
        for y in Y_blocks[i]:
            for s in S_blocks[i]:
                add_arc(y, s)

    # 3. Complete bipartite Vp_i -> Y_i (4k -> 3k)
    for i in range(m):
        for vp in Vp_blocks[i]:
            for y in Y_blocks[i]:
                add_arc(vp, y)

    # 4. Random regular Y -> X: out-deg 2k-1 from Y, in-deg 4k into X
    Y_all = [v for blk in Y_blocks for v in blk]
    for u, v in regular_bipartite_edges(Y_all, X, 2 * k - 1, d, rng):
        add_arc(u, v)

    # 5. Random regular X -> B: out-deg 4k from X, in-deg 4k into B
    for u, v in regular_bipartite_edges(X, B, d, d, rng):
        add_arc(u, v)

    # 6. Random regular U -> Vp: out-deg 4k from U, in-deg 4k into Vp
    Vp_all = [v for blk in Vp_blocks for v in blk]
    U_to_Vp = regular_bipartite_edges(U, Vp_all, d, d, rng)
    forbidden_Vp_U = set()
    for u, v in U_to_Vp:
        add_arc(u, v)
        forbidden_Vp_U.add((v, u))

    # 7. Arcs into U: S (out 3k), Vp (out k, avoiding reverse of U->Vp), B (out 4k)
    S_all = [v for blk in S_blocks for v in blk]
    stubs_L = []
    for s in S_all:
        stubs_L.extend([s] * (3 * k))
    for vp in Vp_all:
        stubs_L.extend([vp] * k)
    for b in B:
        stubs_L.extend([b] * d)
    stubs_R = []
    for u in U:
        stubs_R.extend([u] * d)
    assert len(stubs_L) == len(stubs_R)

    placed = False
    for attempt in range(200):
        rng.shuffle(stubs_R)
        adj_tmp = {v: set() for v in S_all + Vp_all + B}
        edges = []
        bad = []
        for a, b_node in zip(stubs_L, stubs_R):
            if b_node in adj_tmp[a] or (a, b_node) in forbidden_Vp_U:
                bad.append((a, b_node))
            else:
                adj_tmp[a].add(b_node)
                edges.append((a, b_node))
        ok = True
        for a, b_node in bad:
            fixed = False
            for _ in range(300):
                idx_e = rng.randrange(len(edges))
                x, y = edges[idx_e]
                if (
                    y not in adj_tmp[a]
                    and b_node not in adj_tmp[x]
                    and (a, y) not in forbidden_Vp_U
                    and (x, b_node) not in forbidden_Vp_U
                ):
                    adj_tmp[x].remove(y)
                    adj_tmp[x].add(b_node)
                    adj_tmp[a].add(y)
                    edges[idx_e] = (x, b_node)
                    edges.append((a, y))
                    fixed = True
                    break
            if not fixed:
                ok = False
                break
        if ok:
            for a, b_node in edges:
                add_arc(a, b_node)
            placed = True
            break
    assert placed, "Failed to place arcs into U"

    layers = {
        "S": S_all,
        "S_blocks": S_blocks,
        "Y": Y_all,
        "Y_blocks": Y_blocks,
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


def audit_D_obs(m, k, seed=42):
    n, d, out_adj, in_adj, layers = make_D_obs(m, k, seed=seed)
    for v in range(n):
        assert len(out_adj[v]) == d, f"out_deg({v})={len(out_adj[v])} != {d}"
        assert len(in_adj[v]) == d, f"in_deg({v})={len(in_adj[v])} != {d}"
        assert v not in out_adj[v]
        assert out_adj[v].isdisjoint(in_adj[v]), f"2-cycle at {v}"

    balls = [two_step_in_ball(in_adj, v) for v in range(n)]
    layer_stats = {}
    for name in ["S", "Y", "Vp", "U", "X", "B"]:
        sizes = [len(balls[v]) for v in layers[name]]
        layer_stats[name] = (min(sizes), max(sizes))

    S_max = layer_stats["S"][1]
    B_min = min(layer_stats[nm][0] for nm in ["Y", "Vp", "U", "X", "B"])

    rng = random.Random(seed + 100)
    worst_rem_B = 0
    any_B_in_Npp = False
    for _ in range(5):
        Q_S = [rng.choice(blk) for blk in layers["S_blocks"]]
        Npm = set(Q_S)
        Np = set(Q_S)
        for q in Q_S:
            Np.update(out_adj[q])
            Npm.update(out_adj[q])
            Npm.update(in_adj[q])
        Npp = set(Np)
        for v in Np:
            Npp.update(out_adj[v])
        W = set(range(n)) - Npm
        for w in layers["B"]:
            if w in Npp:
                any_B_in_Npp = True
            rem = len(balls[w] & W)
            if rem > worst_rem_B:
                worst_rem_B = rem

    # N^+-deletion peeling of S
    alive = set(range(n))
    total_arcs = n * d
    steps_S = 0
    S_set = set(layers["S"])
    while True:
        rem_S = [v for v in S_set if v in alive]
        if not rem_S:
            break
        q = rem_S[0]
        to_del = {q} | (out_adj[q] & alive)
        alive -= to_del
        steps_S += 1
    rem_arcs_after_S = sum(len(out_adj[v] & alive) for v in alive)
    frac_destroyed_S = 1.0 - rem_arcs_after_S / total_arcs

    # Check a large QK of D_obs: Q_S U X? Wait: X has no arcs to S, S has no arcs to X!
    # And X 1-covers B, S 1-covers S U (most of U), what about Y?
    # Check if Y itself is an independent set -> 2-covers S, X, B, U, Vp?
    # Y -> S -> U (2-covers S, U), Y -> X -> B (2-covers X, B), leaves Vp uncovered!
    # What about Q_Y U Q_Vp? Vp -> Y, not independent.
    # What about Q = Q_S U X U {some Vp}? S -> U, Vp -> Y, X -> B: S, Vp, X are mutually non-adjacent!
    Q_large = [blk[0] for blk in layers["S_blocks"]] + list(layers["X"]) + [blk[0] for blk in layers["Vp_blocks"]]
    # Check independence of Q_large
    Q_set = set(Q_large)
    indep = all(out_adj[u].isdisjoint(Q_set) for u in Q_set)
    Np_Q = set(Q_set)
    for u in Q_set:
        Np_Q.update(out_adj[u])
    Npp_Q = set(Np_Q)
    for v in Np_Q:
        Npp_Q.update(out_adj[v])
    is_qk = indep and (len(Npp_Q) == n)

    print(
        f"D_obs(m={m}, k={k}): n={n}, d={d}, n^(2/3)={n**(2/3):.1f}, n/d={n/d:.1f} | "
        f"EXACT {d}-REG ORIENTED"
    )
    print(
        f"  |N^{{--}}| by layer: "
        + ", ".join(f"{nm}=[{mn},{mx}]" for nm, (mn, mx) in layer_stats.items())
    )
    print(
        f"  Persistent gap: S_max={S_max} (={S_max/d:.2f}d) vs B_min={B_min} (={B_min/n:.3f}n)"
    )
    print(
        f"  Mandatory interference on B: any_B_in_N++[Q_S]={any_B_in_Npp}, "
        f"max_{{w in B}} |N^{{--}}[w] \\ N^pm[Q_S]| = {worst_rem_B} (d+1={d+1})"
    )
    print(
        f"  N^+-peeling of S: steps={steps_S} (n/d={n/d:.1f}), "
        f"arcs destroyed={frac_destroyed_S:.3f} (>0.5? {frac_destroyed_S > 0.5})"
    )
    print(
        f"  Explicit QK Q_S U X U Vp_rep: indep={indep}, is_QK={is_qk}, "
        f"|N^+[Q]|={len(Np_Q)} ({len(Np_Q)/n:.3f}n)"
    )


if __name__ == "__main__":
    for m, k in [(4, 3), (4, 5), (8, 5), (8, 8), (12, 8)]:
        audit_D_obs(m, k)
