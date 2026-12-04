#!/usr/bin/env python3
"""Construct and analyze H10_built: 10-vertex co-bipartite source-free in-dom-free digraph with 0 outside union(Q(D))."""
from fractions import Fraction
from exact_dual_lp import get_qks, qk_cov1, blockers, solve_fh_exact, analyze_dual
from probe_self_sufficient import check_vertex_self_sufficient
from inspect_hard_cobip import is_indom_free, mask_to_list

def build_h10_cobip():
    """
    S1 = {0, 1, 2, 3}  (0 -> 1,2,3; 1->2->3->1)
    S2 = {4, 5, 6, 7, 8, 9} where B(0) = {4,5,6} (4->5->6->4), M(0) = {7,8,9} (7->8->9->7).
    Inside S2:
      m_i (=7+i) -> b_i (=4+i), and b_{i+1}, b_{i+2} -> m_i (Wait: then m_i->b_i->b_{i+1}, missing b_{i+2}!).
    Between S1 and S2:
      b_i -> 0
      b_i -> y_i (=1+i), nonadj to y_{i+1}, y_{i+2}
      y_i -> m_i, m_{i+1} -> y_i, m_{i+2} nonadj to y_i (check indom-free!)
    """
    n = 10
    arcs = []
    # S1: 0 -> 1,2,3; 1->2->3->1
    for i in range(3):
        arcs.append((0, 1 + i))
        arcs.append((1 + i, 1 + (i + 1) % 3))
    # S2: B(0)={4,5,6}, M(0)={7,8,9}
    for i in range(3):
        arcs.append((4 + i, 4 + (i + 1) % 3))
        arcs.append((7 + i, 7 + (i + 1) % 3))
        # m_i -> b_i; b_{i+1} -> m_i; b_{i+2} -> m_i
        arcs.append((7 + i, 4 + i))
        arcs.append((4 + (i + 1) % 3, 7 + i))
        arcs.append((4 + (i + 2) % 3, 7 + i))
    # Cross S1-S2
    for i in range(3):
        arcs.append((4 + i, 0)) # b_i -> 0
        # Keep b_i nonadjacent to all y_j so NO QK in Q_1(0) covers all of {1,2,3}!
        arcs.append((7 + i, 1 + i))
    return n, arcs

if __name__ == "__main__":
    n, arcs = build_h10_cobip()
    out_m = [0] * n; in_m = [0] * n
    for u, v in arcs:
        out_m[u] |= (1 << v); in_m[v] |= (1 << u)
    print("Source-free:", all(in_m[x] != 0 for x in range(n)))
    print("In-dom-free:", is_indom_free(n, out_m, in_m))
    # Check co-bipartite
    is_cb = True
    for a, b in [(0, 4), (4, 10)]:
        for i in range(a, b):
            for j in range(i + 1, b):
                if not (((out_m[i] >> j) & 1) or ((out_m[j] >> i) & 1)):
                    is_cb = False
    print("Co-bipartite (4,6):", is_cb)
    qks = get_qks(n, out_m, in_m)
    covs = [qk_cov1(q, out_m) for q in qks]
    print(f"|Q(D)| = {len(qks)}:", [mask_to_list(q, n) for q in qks])
    for x in range(n):
        q1_x = [c for c in covs if (c >> x) & 1]
        tx = check_vertex_self_sufficient(n, x, out_m, in_m, q1_x)
        bx = mask_to_list(blockers(x, out_m, in_m), n)
        in_q = any((q >> x) & 1 for q in qks)
        is_1oc = any((c & out_m[x]) == out_m[x] for c in q1_x)
        print(f"  v={x}: in_Q={in_q}, 1oc={is_1oc}, t(x)={tx}, B(x)={bx}")
    analyze_dual("H10_built (Full Q1)", n, arcs, restrict_cx=False)
    analyze_dual("H10_built (C_x)", n, arcs, restrict_cx=True)
