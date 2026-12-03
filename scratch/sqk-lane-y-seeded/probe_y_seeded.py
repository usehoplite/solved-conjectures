#!/usr/bin/env python3
"""
Construct and test:
1. D_XL-kill(p): exact d-regular oriented digraph (Lane 20)
2. D_cascade(p): exact d-regular oriented No-Gap Cascade modification of D_XL-kill(p)
   where bridge P_k receives all its in-arcs from Y_k (instead of all of Y),
   so |N^{--}_D[q]| grows linearly with layer i (defeating Theorem 2 / One-Sided N^+-Exclusion!).
3. Test all algorithms:
   - Theorem 1 / Iterative One-Sided N^+-Exclusion
   - Theorem 2 / No-Gap check
   - Iterated Theorem B + Reverse-Lifting
   - Y-Seeded Sampling + Q_U-Unstepping / CL-Unstepping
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


def two_in_ball_sizes(out_adj, in_adj, alive=None):
    n = len(out_adj)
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
    """For every v in V, compute |N^{--}_D[v] cap R_set| (paths of length <=2 in FULL D)."""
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
    """Fill directed arcs from U_list to V_list matching out_need[u] and in_need[v],
    avoiding loops, existing arcs, and reverse arcs, with 2-switch repair."""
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
    """
    mode='xl_kill': Lane 20 D_XL-kill(p) (P_k receives in-arcs from all Y -> Omega(n) 2-ball for Q_{>=1}).
    mode='cascade': No-Gap Cascade D_cascade(p) (P_k receives all d-1 Y-in-arcs from Y_k only ->
                    |N^{--}_D[q]| grows linearly with layer i, defeating One-Sided N^+-Exclusion!).
    """
    rng = random.Random(seed)
    s = 4
    t = 2 * p
    d = 8 * p * p
    q_per_layer = s * p  # 4p
    y_per_cell = 12      # 12 vertices per (layer i, col r, row r')
    y_per_layer = 12 * p * p

    n_Q = t * q_per_layer         # 8p^2
    n_Y = t * y_per_layer         # 24p^3
    n = n_Q + n_Y

    def q_id(i, r, a):
        return (i * p + r) * s + a

    def y_id(i, r, rp, c):
        return n_Q + ((i * p + r) * p + rp) * y_per_cell + c

    Q_layers = [[q_id(i, r, a) for r in range(p) for a in range(s)] for i in range(t)]
    Y_layers = [[y_id(i, r, rp, c) for r in range(p) for rp in range(p) for c in range(y_per_cell)] for i in range(t)]
    Q_all = [v for L in Q_layers for v in L]

    # Bridge sets P_k subset Y_k: pick 4 vertices per super-column r, distributed across rows rp
    # so that every row rp has the exact same number of P_k vertices (4 per row rp -> symmetric!).
    # Specifically, for each r in range(p), put 4 vertices of P_k in row rp = r!
    # Wait: if P_k has 4 vertices in (r, rp=r), then EVERY column r has 4 vertices of P_k AND
    # EVERY row rp has 4 vertices of P_k! That keeps Z_{r'} and S_{r'} perfectly balanced!
    P_layers = [[y_id(k, r, r, c) for r in range(p) for c in range(s)] for k in range(t)]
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

    # 3. Out-degree dumping Q_i -> Y_0 \ P_0 (balanced across columns r of Y_0 \ P_0!)
    # Notice: Y_0 \ P_0 has (12p - 4) vertices in EACH column r!
    # Give every column r of Y_0 \ P_0 the EXACT same total in-arcs from Q_all!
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
    for k in range(t):
        for j in range(k + 1, t):
            for r in range(p):
                for a in range(s):
                    add_arc(y_id(k, r, r, a), q_id(j, r, a))

    # 5. For mode='cascade': each v in P_k receives all remaining d - in_deg[v] in-arcs from Y_k \ P_k,
    # balanced across rows rp of Y_k \ P_k!
    if mode == "cascade":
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

    # 6. In-arcs of Q_{i,r} from Y \cap S_r, balanced across rows rp!
    for r in range(p):
        # First guarantee every y in Y_{>=i} \cap S_r has an arc to Q_{i,r}
        for i in range(t):
            q_blk = [q_id(i, r, a) for a in range(s)]
            for j in range(i, t):
                for rp in range(p):
                    for c in range(y_per_cell):
                        y = y_id(j, r, rp, c)
                        for step in range(s):
                            q = q_blk[(c + step) % s]
                            if y not in out_adj[q] and q not in out_adj[y] and in_deg[q] < d:
                                add_arc(y, q)
                                break
        # Fill remaining in_deg of Q_Sr from Y_Sr, with EQUAL total out_need per row rp!
        Q_Sr = [q_id(i, r, a) for i in range(t) for a in range(s)]
        q_in_need = {q: d - in_deg[q] for q in Q_Sr}
        tot_q_in = sum(q_in_need.values())
        # Compute how many arcs each row rp in S_r has ALREADY sent to Q_Sr
        row_lists = [[y_id(j, r, rp, c) for j in range(t) for c in range(y_per_cell)] for rp in range(p)]
        # We want final sum_{u in Z_rp} out_deg[u] to be equal across all rp!
        # Since every column r is identical by symmetry, making total out_deg of row rp inside column r
        # equal across rp guarantees Z_{rp} has identical total out_need for all rp!
        cur_row_out = [sum(len(out_adj[u]) for u in row_lists[rp]) for rp in range(p)]
        target_tot = sum(cur_row_out) + tot_q_in
        assert target_tot % p == 0
        target_per_row = target_tot // p
        y_out_need = {}
        Y_Sr = []
        for rp in range(p):
            row_add = target_per_row - cur_row_out[rp]
            assert row_add >= 0, f"row_add={row_add} < 0"
            row_v = sorted(row_lists[rp], key=lambda u: len(out_adj[u]))
            Y_Sr.extend(row_v)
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
        complete_bipartite_oriented(Y_Sr, Q_Sr, y_out_need, q_in_need, out_adj, rng)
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
    return T, R, rounds


def is_valid_qk(n, out_adj, Q):
    Q_set = set(Q)
    for u in Q_set:
        if out_adj[u] & Q_set:
            return False, "not independent"
    n1 = set(Q_set)
    for u in Q_set:
        n1 |= out_adj[u]
    n2 = set(n1)
    for x in n1:
        n2 |= out_adj[x]
    if len(n2) != n:
        return False, f"2-dom={len(n2)}/{n}"
    return True, len(n1)


def y_seeded_unstep_trial(n, d, out_adj, in_adj, Y_set, p_samp, rng):
    I0 = {y for y in Y_set if rng.random() < p_samp}
    I = {u for u in I0 if not ((out_adj[u] | in_adj[u]) & I0)}
    n1_init = set(I)
    for u in I:
        n1_init |= out_adj[u]
    n2 = set(n1_init)
    for x in n1_init:
        n2 |= out_adj[x]
    U = set(range(n)) - n2

    def cl_qk(V_sub):
        rem = set(V_sub)
        stack = []
        while rem:
            v = min(rem, key=lambda x: len(in_adj[x] & rem))
            stack.append(v)
            rem.discard(v)
            rem -= (out_adj[v] & rem)
        Q = set()
        for v in reversed(stack):
            if not (in_adj[v] & Q):
                Q.add(v)
        return Q

    Q_U = cl_qk(U)
    killed = set()
    for q in Q_U:
        killed |= (out_adj[q] & I)
    Q_cand = Q_U | (I - killed)
    valid1, cov1 = is_valid_qk(n, out_adj, Q_cand)

    H = set(range(n)) - n1_init
    Q_H = cl_qk(H)
    killed_H = set()
    for q in Q_H:
        killed_H |= (out_adj[q] & I)
    Q_cl = Q_H | (I - killed_H)
    valid_cl, cov_cl = is_valid_qk(n, out_adj, Q_cl)

    return {
        "init_I": len(I),
        "init_cov": len(n1_init),
        "U_sz": len(U),
        "Q_U_sz": len(Q_U),
        "killed": len(killed),
        "oneshot_valid": valid1,
        "oneshot_cov": cov1 if valid1 else 0,
        "cl_valid": valid_cl,
        "cl_cov": cov_cl,
        "cl_killed": len(killed_H),
    }


def main():
    for mode in ["xl_kill", "cascade"]:
        print(f"\n================ MODE: {mode} ================")
        for p in [2, 3]:
            n, d, out_adj, Q_layers, Y_layers, P_layers = make_tower_digraph(p, mode=mode)
            in_adj = build_in_adj(n, out_adj)
            Q_all = {v for L in Q_layers for v in L}
            Y_all = {v for L in Y_layers for v in L}
            b2 = two_in_ball_sizes(out_adj, in_adj)

            print(f"  p={p}: n={n}, d={d} (d/n^(2/3)={d/n**(2/3):.3f}), exact d-regular oriented VERIFIED")
            layer_q_b2 = [(i, min(b2[v] for v in Q_layers[i]), max(b2[v] for v in Q_layers[i])) for i in range(len(Q_layers))]
            print(f"    |N^--_D[Q_i]| by layer: {layer_q_b2}")
            min_y_b2 = min(b2[v] for v in Y_all)
            print(f"    min |N^--_D[Y]| = {min_y_b2} ({min_y_b2/n:.3f} n)")

            K_test = max(b2[v] for v in Q_layers[0]) + 1
            T, R, rounds = test_one_sided_exclusion(n, d, out_adj, in_adj, K_test)
            print(f"    One-Sided N^+-Excl (K={K_test}): rounds={rounds}, |T|={len(T)} (|T cap Q|={len(T & Q_all)}), |R|={len(R)} ({len(R)/n:.3f} n)")

            rng = random.Random(123)
            for mult in [2, 4]:
                res = [y_seeded_unstep_trial(n, d, out_adj, in_adj, Y_all, 1.0 / (mult * d), rng) for _ in range(5)]
                avg_init = sum(r["init_cov"] for r in res) / len(res)
                avg_cl = sum(r["cl_cov"] for r in res) / len(res)
                avg_U = sum(r["U_sz"] for r in res) / len(res)
                avg_k = sum(r["killed"] for r in res) / len(res)
                ok_1 = sum(1 for r in res if r["oneshot_valid"])
                print(f"    Y-seed (p=1/{mult}d): init_cov={avg_init/n:.3f}n, |U|={avg_U:.1f}, killed={avg_k:.1f}, 1shot_ok={ok_1}/5, CL_cov={avg_cl/n:.3f}n")


if __name__ == "__main__":
    main()
