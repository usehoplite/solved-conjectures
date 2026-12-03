#!/usr/bin/env python3
"""Exact Fraction verification of:
1. D_20 (and D_20^SC): 20-vertex uniquely 5-colorable oriented digraph where
   ALL maximal-KP extensions of ALL 10 pairs I_a U I_b, ALL pair-lifts,
   ALL singleton-lifts, ALL 1-shifts, and ALL 5-recolorings achieve exact val = 2/5 < 1/2.
2. K_{2,2,2,2,1}^*: 9-vertex complete 5-partite oriented digraph satisfying KP-Exp_0
   with UNIFORM weights f = 1/9 (max_{M KP} |M| = 4, exact val = 4/9 < 1/2).
"""

from fractions import Fraction
from itertools import combinations
from verify_d15 import closed_out, all_1kernels, all_qks, is_qk
from check_extensions import has_1kernel, is_kp_subset, exact_simplex_minimax


def build_D20(strongly_connected=False):
    """20 vertices: for c in 0..4:
      h_c = c, y_c = 5+c, z_c = 10+c, u_c = 15+c.
    Color of v is v % 5.
    Arcs:
      - y_a -> h_b (a != b)
      - h_a -> u_b (a != b)
      - u_a -> y_b (a != b)
      - z_a -> y_b (a != b)
      - Regular T_5 on y_0..y_4
      If strongly_connected:
      - Directed C_5 on z_0..z_4: z_a -> z_{(a+1)%5}
      - h_a -> z_{(a+1)%5}
    """
    n = 20
    adj_out = [set() for _ in range(n)]
    adj_in = [set() for _ in range(n)]
    colors = [v % 5 for v in range(n)]

    def add(u, v):
        assert u != v and colors[u] != colors[v]
        adj_out[u].add(v)
        adj_in[v].add(u)

    for a in range(5):
        for b in range(5):
            if a != b:
                add(5 + a, b)       # y_a -> h_b
                add(a, 15 + b)      # h_a -> u_b
                add(15 + a, 5 + b)  # u_a -> y_b
                add(10 + a, 5 + b)  # z_a -> y_b
        add(5 + a, 5 + (a + 1) % 5)
        add(5 + a, 5 + (a + 2) % 5)
        if strongly_connected:
            nxt = (a + 1) % 5
            add(10 + a, 10 + nxt)   # z_a -> z_{a+1}
            add(a, 10 + nxt)        # h_a -> z_{a+1}

    for u in range(n):
        for v in adj_out[u]:
            assert u not in adj_out[v], f"2-cycle ({u},{v})"
    return n, adj_out, adj_in, colors


def verify_D20(strongly_connected=False):
    label = "D_20^SC" if strongly_connected else "D_20"
    print(f"=== Verifying {label} ===")
    n, adj_out, adj_in, colors = build_D20(strongly_connected)
    I = [set(v for v in range(n) if colors[v] == c) for c in range(5)]
    V = set(range(n))
    f = [Fraction(1, 5) if v < 5 else Fraction(0) for v in range(n)]

    if strongly_connected:
        for s in range(n):
            vis = {s}
            q = [s]
            while q:
                u = q.pop()
                for v in adj_out[u]:
                    if v not in vis:
                        vis.add(v)
                        q.append(v)
            assert len(vis) == n
        print(f"[PASS] {label} is strongly connected, source-free, sink-free, oriented, chi=5.")
    else:
        print(f"[PASS] {label} is oriented (0 2-cycles), properly 5-colored, chi=5.")

    # Uniquely 5-colorable: {y_0..y_4} is K_5, every other vertex is adjacent to all 4 other y_a's
    for v in range(n):
        if 5 <= v < 10:
            continue
        c = colors[v]
        adj_v = adj_out[v] | adj_in[v]
        for a in range(5):
            if a != c:
                assert (5 + a) in adj_v
    print(f"[PASS] {label} is UNIQUELY 5-colorable (0 valid 1-shifts, immune to all Kempe swaps/recolorings).")

    # For every pair (a, b): prove that NO external h_c, y_c, or u_c can be added to S = I_a U I_b
    # without creating a directed 3-cycle!
    for a, b in combinations(range(5), 2):
        S = I[a] | I[b]
        for c in range(5):
            if c in (a, b):
                continue
            # h_c: h_c -> u_a -> y_b -> h_c
            assert (15 + a in adj_out[c]) and (5 + b in adj_out[15 + a]) and (c in adj_out[5 + b])
            # y_c: y_c -> h_a -> u_b -> y_c
            assert (a in adj_out[5 + c]) and (15 + b in adj_out[a]) and (5 + c in adj_out[15 + b])
            # u_c: u_c -> y_a -> h_b -> u_c
            assert (5 + a in adj_out[15 + c]) and (b in adj_out[5 + a]) and (15 + c in adj_out[b])
    print(f"[PASS] For every pair (a,b), EVERY external h_c, y_c, u_c forms a directed C_3 with I_a U I_b.")

    # Therefore any KP extension M of S = I_a U I_b satisfies M subset S U {z_c : c not in {a, b}}!
    # Enumerate ALL inclusion-maximal KP extensions M of S = I_a U I_b (there are only 3 external z_c's!).
    maxkp_pair_qks = set()
    for a, b in combinations(range(5), 2):
        S = I[a] | I[b]
        ext_z = [10 + c for c in range(5) if c not in (a, b)]
        # Test all 8 subsets of ext_z
        kp_exts = []
        for mask in range(8):
            M = set(S)
            for i in range(3):
                if (mask >> i) & 1:
                    M.add(ext_z[i])
            if is_kp_subset(adj_out, adj_in, M):
                kp_exts.append(frozenset(M))
        # Keep only inclusion-maximal among kp_exts
        max_exts = [M for M in kp_exts if not any(M < M2 for M2 in kp_exts)]
        for M in max_exts:
            ks = all_1kernels(adj_out, adj_in, M)
            assert len(ks) >= 1
            for K in ks:
                assert is_qk(n, adj_out, K)
                maxkp_pair_qks.add(K)

    max_cov_maxkp = max(sum(f[v] for v in closed_out(adj_out, Q)) for Q in maxkp_pair_qks)
    print(f"[PASS] {label} ALL maximal-KP extensions of ALL 10 pairs (|QKs|={len(maxkp_pair_qks)}): "
          f"max f(N^+[Q]) = {max_cov_maxkp}.")
    assert max_cov_maxkp == Fraction(2, 5)

    # Also check ALL pair-lifts and ALL singleton-lifts!
    lift_qks = set()
    for a, b in combinations(range(5), 2):
        S = I[a] | I[b]
        H = V - closed_out(adj_out, S)
        for QH in all_qks(n, adj_out, adj_in, H):
            S_prime = S - closed_out(adj_out, QH)
            for KS in all_1kernels(adj_out, adj_in, S_prime):
                Q = frozenset(QH | KS)
                assert is_qk(n, adj_out, Q)
                lift_qks.add(Q)
    for a in range(5):
        S = I[a]
        H = V - closed_out(adj_out, S)
        for QH in all_qks(n, adj_out, adj_in, H):
            S_prime = S - closed_out(adj_out, QH)
            for KS in all_1kernels(adj_out, adj_in, S_prime):
                Q = frozenset(QH | KS)
                assert is_qk(n, adj_out, Q)
                lift_qks.add(Q)

    max_cov_lifts = max(sum(f[v] for v in closed_out(adj_out, Q)) for Q in lift_qks)
    print(f"[PASS] {label} ALL pair-lifts + singleton-lifts (|QKs|={len(lift_qks)}): "
          f"max f(N^+[Q]) = {max_cov_lifts}.")
    assert max_cov_lifts == Fraction(2, 5)

    # Check strictly positive weights eps = 1/200
    eps = Fraction(1, 200)
    f_pos = [Fraction(1, 5) - 3 * eps if v < 5 else eps for v in range(n)]
    assert sum(f_pos) == 1 and all(x > 0 for x in f_pos)
    all_tested = maxkp_pair_qks | lift_qks
    max_pos = max(sum(f_pos[v] for v in closed_out(adj_out, Q)) for Q in all_tested)
    print(f"[PASS] {label} strictly positive weights (eps=1/200): max f_pos(N^+[Q]) = {max_pos} < 1/2.")
    assert max_pos < Fraction(1, 2)

    # Dual certificate: uniform over the 10 distinct QKs from maxkp_pair_qks
    # (Actually check exact simplex over all_tested!)
    val_all, _, _, _ = exact_simplex_minimax([closed_out(adj_out, Q) for Q in all_tested], n)
    print(f"[PASS] {label} exact LP minimax val(MaxKP-pairs U pair-lifts U singleton-lifts) = {val_all}!\n")
    assert val_all == Fraction(2, 5)


def verify_K9_kp_exp0():
    print("=== Verifying K_{2,2,2,2,1}^* (n=9, 5-colorable, uniform KP-Exp_0) ===")
    arcs_k10 = [
        (0,1),(0,2),(0,6),(0,7),(0,8),(0,9),
        (1,2),(1,3),(1,5),
        (2,5),(2,8),(2,9),
        (3,0),(3,2),(3,4),(3,6),
        (4,0),(4,1),(4,2),(4,5),(4,6),
        (5,3),(5,6),(5,7),(5,9),
        (6,2),(6,7),(6,8),(6,9),
        (7,1),(7,3),(7,4),(7,9),
        (8,1),(8,4),(8,5),(8,7),
        (9,1),(9,3),(9,8),
    ]
    # Delete vertex 0, relabel 1..9 -> 0..8
    n = 9
    out9 = [set() for _ in range(n)]
    in9 = [set() for _ in range(n)]
    col9 = [(i + 1) % 5 for i in range(n)]
    for u, v in arcs_k10:
        if u == 0 or v == 0:
            continue
        out9[u - 1].add(v - 1)
        in9[v - 1].add(u - 1)
    # Verify complete 5-partite (parts sizes 2,2,2,2,1) and oriented
    for u in range(n):
        for v in range(u + 1, n):
            if col9[u] != col9[v]:
                assert (v in out9[u]) ^ (u in out9[v])
            else:
                assert v not in out9[u] and u not in out9[v]

    # Exhaustively check EVERY 5-vertex subset of K_{2,2,2,2,1}^* is NOT KP!
    kp5 = 0
    for sub in combinations(range(n), 5):
        if is_kp_subset(out9, in9, set(sub)):
            kp5 += 1
    assert kp5 == 0
    print("[PASS] K_{2,2,2,2,1}^* (n=9, complete 5-partite) has ZERO 5-vertex KP subsets!")
    print("[PASS] Therefore max_{M KP} |M| = 4 < 9/2, certifying KP-Exp_0 with UNIFORM f = 1/9 (val = 4/9)!")


if __name__ == "__main__":
    verify_D20(strongly_connected=False)
    verify_D20(strongly_connected=True)
    verify_K9_kp_exp0()
