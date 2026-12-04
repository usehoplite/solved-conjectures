from fractions import Fraction
from exact_lp import (
    closed_out_nbrs,
    is_independent,
    is_oriented,
    is_qk,
    is_source_free,
    solve_lp_max_min_game,
    two_step_out_nbrs,
)
from probe_noncl_wlqk import all_qks


def analyze_small_fsqk(name, n, adj, Q0_mask):
    full = (1 << n) - 1
    U_mask = full ^ Q0_mask
    q_verts = [v for v in range(n) if (Q0_mask >> v) & 1]
    allD = all_qks(n, adj)

    def solve_fam(fam_set):
        rows = []
        for Q in sorted(fam_set):
            rows.append([Fraction(1) if ((Q >> v) & 1) else Fraction(0) for v in q_verts])
        if not rows:
            return None, None
        v, w, _ = solve_lp_max_min_game(rows)
        return v, w

    # 1. True FSQK
    v_true, _ = solve_fam(set(allD))

    # 2. CL-Any-V (unpruned) & CL-Any-V-pruned
    cl_unp = set()
    cl_pr = set()
    for v in range(n):
        rem = full & ~closed_out_nbrs(n, adj, 1 << v)
        for qp in all_qks_sub(n, adj, rem):
            has_in = any(((adj[y] >> v) & 1) for y in range(n) if (qp >> y) & 1)
            L = qp if has_in else (qp | (1 << v))
            assert is_qk(n, adj, L)
            cl_unp.add(L)
            for F in allD:
                if (F & ~L) == 0:
                    cl_pr.add(F)

    # 3. IS-CL-Any-V (unpruned)
    is_cl_unp = set()
    for S in range(1, 1 << n):
        if not is_independent(n, adj, S):
            continue
        rem = full & ~closed_out_nbrs(n, adj, S)
        for qp in all_qks_sub(n, adj, rem):
            L = qp
            m = S
            while m:
                lsb = m & -m
                s = lsb.bit_length() - 1
                if not any(((adj[y] >> s) & 1) for y in range(n) if (qp >> y) & 1):
                    L |= lsb
                m ^= lsb
            assert is_qk(n, adj, L)
            is_cl_unp.add(L)

    # 4. Direct-2Step-U & A5-pruned (with D-pruning)
    d2u = set()
    a5_pr = set()
    for S in range(1, 1 << n):
        if (S & Q0_mask) != 0 or not is_independent(n, adj, S):
            continue
        rem1 = full & ~closed_out_nbrs(n, adj, S)
        for qp in all_qks_sub(n, adj, rem1):
            L = qp
            m = S
            while m:
                lsb = m & -m
                s = lsb.bit_length() - 1
                if not any(((adj[y] >> s) & 1) for y in range(n) if (qp >> y) & 1):
                    L |= lsb
                m ^= lsb
            for F in allD:
                if (F & ~L) == 0:
                    a5_pr.add(F)
        rem2 = full & ~two_step_out_nbrs(n, adj, S)
        for qp in all_qks_sub(n, adj, rem2):
            F = S | qp
            if is_independent(n, adj, F):
                for Q in allD:
                    if (Q & ~F) == 0:
                        d2u.add(Q)

    v_cl_unp, w_cl_unp = solve_fam(cl_unp)
    v_is_cl_unp, _ = solve_fam(is_cl_unp)
    v_cl_pr, _ = solve_fam(cl_pr)
    v_d2u, _ = solve_fam(d2u)
    v_a5_pr, _ = solve_fam(a5_pr)
    v_union, w_union = solve_fam(d2u | a5_pr)

    print(f"=== {name} (n={n}, ori={is_oriented(n,adj)}, sf={is_source_free(n,adj)}, |Q(D)|={len(allD)}) ===")
    print(f"  true FSQK                 = {v_true}")
    print(f"  CL-Any-V (unpruned)       = {v_cl_unp}  (w*={w_cl_unp})")
    print(f"  IS-CL-Any-V (unpruned)    = {v_is_cl_unp}")
    print(f"  CL-Any-V-pruned           = {v_cl_pr}")
    print(f"  Direct-2Step-U            = {v_d2u}")
    print(f"  A5-pruned                 = {v_a5_pr}")
    print(f"  Direct-2Step-U U A5-pruned= {v_union}")
    return v_cl_pr, v_union


def all_qks_sub(n, adj, sub):
    qks = []
    verts = [v for v in range(n) if (sub >> v) & 1]

    def dfs(idx, mask, blocked):
        if idx == len(verts):
            n1 = mask
            m = mask
            while m:
                lsb = m & -m
                n1 |= (adj[lsb.bit_length() - 1] & sub)
                m ^= lsb
            n2 = n1
            m = n1
            while m:
                lsb = m & -m
                n2 |= (adj[lsb.bit_length() - 1] & sub)
                m ^= lsb
            if n2 == sub:
                qks.append(mask)
            return
        u = verts[idx]
        dfs(idx + 1, mask, blocked)
        if not ((blocked >> u) & 1):
            nb = adj[u] & sub
            for v in verts:
                if (adj[v] >> u) & 1:
                    nb |= (1 << v)
            dfs(idx + 1, mask | (1 << u), blocked | nb | (1 << u))

    dfs(0, 0, 0)
    return qks


def main():
    # 1. Inspect G7_CLAnyV_CE from SA
    adj7 = [42, 29, 11, 71, 8, 14, 11]
    analyze_small_fsqk("G7_CLAnyV_CE (digon)", 7, adj7, 112)

    # 2. Test G6_A5 + cyclic back-arcs!
    # Recall G6_A5: U={0,1,2} is K3_digon (complete digon on 0,1,2), Q0={3,4,5},
    # with i -> i+3 and (i+1)%3 -> i+3? Wait: in G6_A5, what are the arcs?
    # In G6_A5: U={0,1,2} has digons 0<->1, 1<->2, 2<->0; 0->3, 1->4, 2->5 (no back-arcs).
    # Wait: if U is complete digon and i->q_i, then N^+[0]={0,1,2,3}, so D-N^+[0]={4,5} -> Q'={4,5} (weight 2/3!).
    # NOW ADD BACK-ARCS q_i -> (i+1)%3 (making G6_A5_back)!
    adj_g6a5 = [
        (1 << 1) | (1 << 2) | (1 << 3),
        (1 << 0) | (1 << 2) | (1 << 4),
        (1 << 0) | (1 << 1) | (1 << 5),
        0,
        0,
        0,
    ]
    analyze_small_fsqk("G6_A5 (baseline)", 6, adj_g6a5, 0b111000)

    adj_g6a5_b1 = list(adj_g6a5)
    adj_g6a5_b1[3] = 1 << 1
    adj_g6a5_b1[4] = 1 << 2
    adj_g6a5_b1[5] = 1 << 0
    analyze_small_fsqk("G6_A5 + cyclic back q_i->(i+1)", 6, adj_g6a5_b1, 0b111000)

    # What if q_i -> ALL of U \ {i}?
    adj_g6a5_b2 = list(adj_g6a5)
    adj_g6a5_b2[3] = (1 << 1) | (1 << 2)
    adj_g6a5_b2[4] = (1 << 0) | (1 << 2)
    adj_g6a5_b2[5] = (1 << 0) | (1 << 1)
    analyze_small_fsqk("G6_A5 + full back q_i->U\\{i}", 6, adj_g6a5_b2, 0b111000)


if __name__ == "__main__":
    main()
