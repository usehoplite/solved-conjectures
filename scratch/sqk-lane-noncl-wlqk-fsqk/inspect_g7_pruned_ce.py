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
from inspect_g7_and_g6a5 import all_qks_sub, analyze_small_fsqk
from probe_noncl_wlqk import all_qks
from test_d3_sc_and_iscl import is_strongly_connected


def main():
    adj = [70, 37, 19, 5, 9, 14, 7]
    n = 7
    Q0 = 112  # {4, 5, 6}
    print(f"G7_CLAnyV_pruned_CE: n={n}, sf={is_source_free(n, adj)}, ori={is_oriented(n, adj)}, SC={is_strongly_connected(n, adj)}")
    for u in range(n):
        outs = [v for v in range(n) if (adj[u] >> v) & 1]
        print(f"  {u} -> {outs}")
    analyze_small_fsqk("G7_CLAnyV_pruned_CE", n, adj, Q0)

    # Also check IS-CL-Any-V-pruned (ANY IS S subseteq V, WITH D-pruning!)
    full = (1 << n) - 1
    allD = all_qks(n, adj)
    is_cl_pr = set()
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
            for F in allD:
                if (F & ~L) == 0:
                    is_cl_pr.add(F)
    q_verts = [4, 5, 6]
    rows = [[Fraction(1) if ((Q >> v) & 1) else Fraction(0) for v in q_verts] for Q in sorted(is_cl_pr)]
    v_is_cl_pr, w_is_cl_pr, _ = solve_lp_max_min_game(rows)
    print(f"  IS-CL-Any-V-pruned        = {v_is_cl_pr}  (w*={w_is_cl_pr}, |fam|={len(is_cl_pr)}/{len(allD)})")

    # Check which QKs of D are missed by CL-Any-V-pruned!
    cl_pr = set()
    for v in range(n):
        rem = full & ~closed_out_nbrs(n, adj, 1 << v)
        for qp in all_qks_sub(n, adj, rem):
            has_in = any(((adj[y] >> v) & 1) for y in range(n) if (qp >> y) & 1)
            L = qp if has_in else (qp | (1 << v))
            for F in allD:
                if (F & ~L) == 0:
                    cl_pr.add(F)
    missed = [Q for Q in allD if Q not in cl_pr]
    print(f"  CL-Any-V-pruned reaches {len(cl_pr)}/{len(allD)} QKs; missed QKs:")
    for Q in missed:
        verts = [u for u in range(n) if (Q >> u) & 1]
        print(f"    Q = {verts}, Q cap Q0 = {[u for u in verts if u >= 4]}")


if __name__ == "__main__":
    main()
