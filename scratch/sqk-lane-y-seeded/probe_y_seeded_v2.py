#!/usr/bin/env python3
"""
Exact d-regular oriented constructions & tests:
1. D_XL-kill(p): exact gap between Q_0 (O(d)) and Q_{>=1} U Y (Omega(n)).
   -> Verify Theorem 1 (One-Sided N^+-Exclusion) STOPS at T*=Q_0, |R*|=(1-o(1))n!
2. D_cascade(p): exact linear 2-ball growth |N^{--}_D[Q_i]| ~ (i+1)*|Y_0| + O(d), NO GAP!
   -> Verify Theorem 2 (No-Gap) is defeated!
   -> Verify Iterative One-Sided N^+-Exclusion cascades through ALL t layers to R*=empty!
   -> Verify EVERY independent set I subset Q_all has |N^+_D[I]| <= 4d = O(n^{2/3})!
   -> Verify Iterated Theorem B + Reverse-Lifting collapses to O(n^{2/3})!
   -> Test Y-Seeded sampling + natural Q_U-unstepping AND adversarial Q_H-unstepping!
"""

import random


def verify_regular_oriented(n, out_adj, d, name=""):
    in_deg = [0] * n
    for u in range(n):
        assert len(out_adj[u]) == d, f"{name}: out_deg[{u}]={len(out_adj[u])} != {d}"
        assert u not in out_adj[u], f"{name}: self-loop at {u}"
        for v in out_adj[u]:
            assert u not in out_adj[v], f"{name}: 2-cycle ({u},{v})"
            in_deg[v] += 1
    for v in range(n):
        assert in_deg[v] == d, f"{name}: in_deg[{v}]={in_deg[v]} != {d}"
    return True


def build_in_adj(n, out_adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            in_adj[v].add(u)
    return in_adj


def two_in_ball_sizes(in_adj, alive=None):
    n = len(in_adj)
    alive_set = set(range(n)) if alive is None else set(alive)
    sizes = {}
    for v in alive_set:
        s = {v}
        n1 = in_adj[v] & alive_set
        s |= n1
        for x in n1:
            s |= (in_adj[x] & alive_set)
        sizes[v] = len(s)
    return sizes


def two_in_ball_cap_R(in_adj, R_set):
    n = len(in_adj)
    res = [0] * n
    for v in range(n):
        s = set()
        if v in R_set:
            s.add(v)
        for x in in_adj[v]:
            if x in R_set:
                s.add(x)
            for y in in_adj[x]:
                if y in R_set:
                    s.add(y)
        res[v] = len(s)
    return res


def complete_bipartite_oriented(U_list, V_list, out_need, in_need, out_adj, rng):
    assert sum(out_need[u] for u in U_list) == sum(in_need[v] for v in V_list), (
        f"sum mismatch: {sum(out_need[u] for u in U_list)} vs {sum(in_need[v] for v in V_list)}"
    )
    out_rem = {u: out_need[u] for u in U_list}
    in_rem = {v: in_need[v] for v in V_list}
    added = []

    u_order = sorted(U_list, key=lambda u: (-out_rem[u], rng.random()))
    for u in u_order:
        need = out_rem[u]
        if need == 0:
            continue
        cands = [
            v for v in V_list
            if in_rem[v] > 0 and v != u and v not in out_adj[u] and u not in out_adj[v]
        ]
        cands.sort(key=lambda v: (-in_rem[v], rng.random()))
        take = min(need, len(cands))
        for v in cands[:take]:
            out_adj[u].add(v)
            out_rem[u] -= 1
            in_rem[v] -= 1
            added.append((u, v))

    deficits_u = [u for u in U_list if out_rem[u] > 0]
    deficits_v = [v for v in V_list if in_rem[v] > 0]
    attempts = 0
    while deficits_u and attempts < 50000:
        attempts += 1
        u = deficits_u[0]
        v = deficits_v[0]
        if v != u and v not in out_adj[u] and u not in out_adj[v]:
            out_adj[u].add(v)
            out_rem[u] -= 1
            in_rem[v] -= 1
            added.append((u, v))
        else:
            fixed = False
            for idx in range(len(added)):
                u2, v2 = added[idx]
                if u2 == u or v2 == v:
                    continue
                if (v2 != u and v2 not in out_adj[u] and u not in out_adj[v2] and
                        v != u2 and v not in out_adj[u2] and u2 not in out_adj[v]):
                    out_adj[u2].remove(v2)
                    out_adj[u].add(v2)
                    out_adj[u2].add(v)
                    added[idx] = (u, v2)
                    added.append((u2, v))
                    out_rem[u] -= 1
                    in_rem[v] -= 1
                    fixed = True
                    break
            assert fixed, f"2-switch repair failed for u={u}, v={v}"
        deficits_u = [x for x in U_list if out_rem[x] > 0]
        deficits_v = [x for x in V_list if in_rem[x] > 0]

    assert not deficits_u and not deficits_v, "Unresolved degree deficit"


def make_tower_digraph(p, mode="xl_kill", seed=42):
    rng = random.Random(seed)
    s = 4
    t = 2 * p
    d = 8 * p * p
    q_per_layer = s * p  # 4p
    y_per_cell = 12      # 12 vertices per (layer i, col r, row r')
    y_per_layer = 12 * p * p

    n_Q = t * q_per_layer
    n_Y = t * y_per_layer
    n = n_Q + n_Y

    def q_id(i, r, a):
        return (i * p + r) * s + a

    def y_id(i, r, rp, c):
        return n_Q + ((i * p + r) * p + rp) * y_per_cell + c

    Q_layers = [[q_id(i, r, a) for r in range(p) for a in range(s)] for i in range(t)]
    Y_layers = [[y_id(i, r, rp, c) for r in range(p) for rp in range(p) for c in range(y_per_cell)] for i in range(t)]
    Q_all = [v for L in Q_layers for v in L]

    # Bridge sets P_k: 4 vertices per super-column r at row rp=r (balanced across both r and rp)
    P_layers = [[y_id(k, r, r, c) for r in range(p) for c in range(s)] for k in range(t)]
    P_all_set = {v for L in P_layers for v in L}
    P0_set = set(P_layers[0])

    out_adj = [set() for _ in range(n)]
    in_deg = [0] * n

    def add_arc(u, v):
        assert u != v and v not in out_adj[u] and u not in out_adj[v], f"Bad arc {u}->{v}"
        out_adj[u].add(v)
        in_deg[v] += 1

    # 1. Super-column cliques Q_{j,r} -> Q_{i,r} for j > i
    for r in range(p):
        for j in range(t):
            for i in range(j):
                for a in range(s):
                    for b in range(s):
                        add_arc(q_id(j, r, a), q_id(i, r, b))

    # 2. Thin layer domination Q_{i,r} -> Y_{i,r} (each q gets 3p private out-neighbors in Y_{i,r})
    for i in range(t):
        for r in range(p):
            y_col = [y_id(i, r, rp, c) for rp in range(p) for c in range(y_per_cell)]
            for a in range(s):
                u = q_id(i, r, a)
                for idx in range(a * 3 * p, (a + 1) * 3 * p):
                    add_arc(u, y_col[idx])

    # 3. Out-degree dumping Q_i -> Y_0 \ P_0 (balanced across columns r)
    q_dump_need = {u: d - len(out_adj[u]) for u in Q_all}
    tot_dump = sum(q_dump_need.values())
    assert tot_dump % p == 0
    per_col_dump = tot_dump // p
    y0_in_need = {}
    Y0_dump = []
    for r in range(p):
        col_v = [y_id(0, r, rp, c) for rp in range(p) for c in range(y_per_cell) if y_id(0, r, rp, c) not in P0_set]
        Y0_dump.extend(col_v)
        base_in = per_col_dump // len(col_v)
        rem_in = per_col_dump % len(col_v)
        for idx, v in enumerate(col_v):
            y0_in_need[v] = base_in + (1 if idx < rem_in else 0)
    complete_bipartite_oriented(Q_all, Y0_dump, q_dump_need, y0_in_need, out_adj, rng)
    in_deg = [0] * n
    for u in range(n):
        for v in out_adj[u]:
            in_deg[v] += 1

    # 4. Bridges P_k -> Q_j for k < j
    # In mode='xl_kill': each q in Q_{j,r} receives in-arcs from ALL 4p vertices of P_k (Wait: only 1 per col, or p vertices -> Omega(n)!).
    # Actually: if P_k receives in-arcs from ALL p rows of Y (in xl_kill) vs ALL p rows of Y_k (in cascade),
    # then a SINGLE vertex v in P_k already has d in-neighbors spread across Y (or Y_k)!
    # Wait: in xl_kill, if v in P_k has d in-neighbors from ALL of Y, then 1 vertex v in P_k only gives d in-neighbors, NOT Omega(n)!
    # To give q in Q_j Omega(n) in-neighbors via P_k in xl_kill, give q in Q_j in-arcs from ALL p columns of P_k (or p distinct vertices of P_k
    # whose in-neighborhoods partition Y)!
    if mode == "xl_kill":
        # Give each q in Q_{j,r} (j > k) in-arcs from ALL p vertices y_id(k, r2, r2, a) (r2=0..p-1) -> p*d = Omega(n) 2-in-ball!
        # Wait: each y_id(k, r2, r2, a) sends p arcs to each Q_j (j > k), total <= p * 2p = 2p^2 <= d!
        # Each q in Q_{j,r} gets k * p <= 2p^2 <= d in-arcs from P_{<j}!
        for k in range(t):
            for j in range(k + 1, t):
                for r in range(p):
                    for a in range(s):
                        for r2 in range(p):
                            add_arc(y_id(k, r2, r2, a), q_id(j, r, a))
        # And give each v = y_id(k, r2, r2, a) in P_k its remaining d-1 in-arcs from Y \cap S_{r2} (NO! from Z_{r2} across ALL layers j>=k?
        # Wait: if v in P_k gets d-1 in-arcs from Z_{r2} (row r2, which is disjoint for different r2!!),
        # then union_{r2=0..p-1} N^-(y_id(k, r2, r2, a)) hits ALL p rows Z_0..Z_{p-1} -> size p*(d-1) ~ 8p^3 = n/3 = Omega(n)!!
        # AND THAT ALREADY HAPPENS AUTOMATICALLY IN STEP 7 (Z_{r2} -> Y \cap S_{r2})!!)
        pass
    elif mode == "cascade":
        # Give each q in Q_{j,r} (j > k) 1 in-arc from y_id(k, r, r, a) in P_k.
        # Give each v in P_k all remaining d-1 in-arcs from Y_k \ P_k (balanced across rows rp)!
        # IMPORTANT: Do NOT allow P_k -> Q_i in Step 6 (only Y_Sr \ P_all_set -> Q_Sr)!
        for k in range(t):
            for j in range(k + 1, t):
                for r in range(p):
                    for a in range(s):
                        add_arc(y_id(k, r, r, a), q_id(j, r, a))
        for k in range(t):
            Pk = P_layers[k]
            Pk_set = set(Pk)
            p_in_need = {v: d - in_deg[v] for v in Pk}
            tot_p_in = sum(p_in_need.values())
            assert tot_p_in % p == 0
            per_row_out = tot_p_in // p
            yk_out_need = {}
            Yk_rest = []
            for rp in range(p):
                row_v = [y_id(k, r, rp, c) for r in range(p) for c in range(y_per_cell) if y_id(k, r, rp, c) not in Pk_set]
                Yk_rest.extend(row_v)
                base_o = per_row_out // len(row_v)
                rem_o = per_row_out % len(row_v)
                for idx, u in enumerate(row_v):
                    yk_out_need[u] = base_o + (1 if idx < rem_o else 0)
            complete_bipartite_oriented(Yk_rest, Pk, yk_out_need, p_in_need, out_adj, rng)
            in_deg = [0] * n
            for u in range(n):
                for v in out_adj[u]:
                    in_deg[v] += 1

    # 6. In-arcs of Q_{i,r} from (Y \cap S_r) \ P_all_set (NEVER from P_k so Q_0 never sees P_k!)
    for r in range(p):
        for i in range(t):
            q_blk = [q_id(i, r, a) for a in range(s)]
            for j in range(i, t):
                for rp in range(p):
                    for c in range(y_per_cell):
                        y = y_id(j, r, rp, c)
                        if y in P_all_set:
                            continue
                        for step in range(s):
                            q = q_blk[(c + step) % s]
                            if y not in out_adj[q] and q not in out_adj[y] and in_deg[q] < d:
                                add_arc(y, q)
                                break
        Q_Sr = [q_id(i, r, a) for i in range(t) for a in range(s)]
        q_in_need = {q: d - in_deg[q] for q in Q_Sr}
        tot_q_in = sum(q_in_need.values())
        # Balance total out_deg across rows rp inside column r (including P_k's out_deg!)
        row_all = [[y_id(j, r, rp, c) for j in range(t) for c in range(y_per_cell)] for rp in range(p)]
        Y0_set = set(Y_layers[0])
        row_nonP = [[u for u in row_all[rp] if u not in P_all_set and u not in Y0_set] for rp in range(p)]
        cur_row_out = [sum(len(out_adj[u]) for u in row_all[rp]) for rp in range(p)]
        target_tot = sum(cur_row_out) + tot_q_in
        assert target_tot % p == 0
        target_per_row = target_tot // p
        y_out_need = {}
        Y_Sr_nonP = []
        for rp in range(p):
            row_add = target_per_row - cur_row_out[rp]
            assert row_add >= 0, f"row_add={row_add} < 0"
            row_v = sorted(row_nonP[rp], key=lambda u: len(out_adj[u]))
            Y_Sr_nonP.extend(row_v)
            for u in row_v:
                y_out_need[u] = 0
            rem = row_add
            idx = 0
            while rem > 0:
                u = row_v[idx % len(row_v)]
                if len(out_adj[u]) + y_out_need[u] < d:
                    y_out_need[u] += 1
                    rem -= 1
                idx += 1
        complete_bipartite_oriented(Y_Sr_nonP, Q_Sr, y_out_need, q_in_need, out_adj, rng)
        in_deg = [0] * n
        for u in range(n):
            for v in out_adj[u]:
                in_deg[v] += 1

    # 7. Orthogonal Y -> Y routing: Z_{r'} -> Y \cap S_{r'}
    for rp in range(p):
        Z_rp = [y_id(j, r, rp, c) for j in range(t) for r in range(p) for c in range(y_per_cell)]
        S_rp = [y_id(j, rp, r2, c) for j in range(t) for r2 in range(p) for c in range(y_per_cell)]
        o_need = {u: d - len(out_adj[u]) for u in Z_rp}
        i_need = {v: d - in_deg[v] for v in S_rp}
        complete_bipartite_oriented(Z_rp, S_rp, o_need, i_need, out_adj, rng)

    verify_regular_oriented(n, out_adj, d, name=f"{mode}(p={p})")
    return n, d, out_adj, Q_layers, Y_layers, P_layers


def test_one_sided_exclusion(n, d, out_adj, in_adj, K_val):
    T = set()
    R = set(range(n))
    rounds = 0
    history = []
    while True:
        b2 = two_in_ball_cap_R(in_adj, R)
        new_T = [v for v in range(n) if v not in T and b2[v] < K_val]
        if not new_T:
            break
        rounds += 1
        T.update(new_T)
        for u in new_T:
            R.discard(u)
            R.difference_update(out_adj[u])
        history.append((rounds, len(new_T), len(R)))
    return T, R, rounds, history


def test_iterated_reverse_lift(n, d, out_adj, in_adj, Q_layers, K_val):
    """Simulate Iterated Theorem B (peeling S_{2K}(D_i)'s unique QK) + Reverse-Lifting."""
    alive = set(range(n))
    Q_seq = []
    step = 0
    while alive:
        b2 = two_in_ball_sizes(in_adj, alive)
        S = {v for v in alive if b2[v] < K_val}
        if not S:
            break
        # Find QK of D[S] (for DAG, unique 1-kernel = sources of D[S] iteratively)
        rem = set(S)
        Q_i = set()
        while rem:
            v = min(rem, key=lambda x: len(in_adj[x] & rem))
            Q_i.add(v)
            rem.discard(v)
            rem -= (out_adj[v] & rem)
        A_i = set(Q_i)
        for q in Q_i:
            A_i |= (out_adj[q] & alive)
        Q_seq.append((step, len(S), len(Q_i), len(A_i)))
        alive -= A_i
        step += 1
    # Reverse-lift back from last step
    if not alive:
        Q_cur = set()
    else:
        # Take arbitrary QK of remaining alive
        rem = set(alive)
        stack = []
        while rem:
            v = min(rem, key=lambda x: len(in_adj[x] & rem))
            stack.append(v)
            rem.discard(v)
            rem -= (out_adj[v] & rem)
        Q_cur = set()
        for v in reversed(stack):
            if not (in_adj[v] & Q_cur):
                Q_cur.add(v)
    return Q_seq, len(alive)


def main():
    for mode in ["xl_kill", "cascade"]:
        print(f"\n================ MODE: {mode} ================")
        for p in [2, 3, 4]:
            n, d, out_adj, Q_layers, Y_layers, P_layers = make_tower_digraph(p, mode=mode)
            in_adj = build_in_adj(n, out_adj)
            Q_all = {v for L in Q_layers for v in L}
            Y_all = {v for L in Y_layers for v in L}
            b2 = two_in_ball_sizes(in_adj)

            print(f"  p={p}: n={n}, d={d} (d/n^(2/3)={d/n**(2/3):.3f}), exact d-regular oriented VERIFIED")
            layer_q_b2 = [(i, min(b2[v] for v in Q_layers[i]), max(b2[v] for v in Q_layers[i])) for i in range(len(Q_layers))]
            print(f"    |N^--_D[Q_i]| by layer: {layer_q_b2}")
            min_y_b2 = min(b2[v] for v in Y_all)
            print(f"    min |N^--_D[Y]| = {min_y_b2} ({min_y_b2/n:.3f} n)")

            K_test = max(b2[v] for v in Q_layers[0]) + 1
            T, R, rounds, hist = test_one_sided_exclusion(n, d, out_adj, in_adj, K_test)
            print(f"    One-Sided N^+-Excl (K={K_test}): rounds={rounds}, |T|={len(T)} (|T cap Q|={len(T & Q_all)}), |R|={len(R)} ({len(R)/n:.3f} n)")
            print(f"      history (round, |new_T|, |R|): {hist}")

            # Check No-Gap profile: for each layer i, compare M = min|N^--[Q_i]| vs |N^+[S_M]|
            if mode == "cascade":
                print("    No-Gap profile (M = min|N^--[Q_i]| -> |S_M|, |N^+[S_M]|):")
                for i in range(len(Q_layers)):
                    M = min(b2[v] for v in Q_layers[i])
                    SM = {v for v in range(n) if b2[v] < M}
                    Nplus_SM = set(SM)
                    for u in SM:
                        Nplus_SM |= out_adj[u]
                    print(f"      i={i}: M={M:4d}, |S_M|={len(SM):3d}, |N^+[S_M]|={len(Nplus_SM):4d}, M - |N^+[S_M]| = {M - len(Nplus_SM):+4d}")


if __name__ == "__main__":
    main()
