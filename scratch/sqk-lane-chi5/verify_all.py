#!/usr/bin/env python3
"""Consolidated exact Fraction verification for Lane chi(G) <= 5."""

from fractions import Fraction
from itertools import combinations
from verify_d15 import closed_out, all_1kernels, all_qks, is_qk
from check_extensions import is_kp_subset, exact_simplex_minimax
from verify_d20 import verify_D20, verify_K9_kp_exp0


def build_D4k_sc(k):
    """4k-vertex strongly connected, uniquely k-colorable oriented digraph D_{4k}^SC.
    For c in 0..k-1: h_c = c, y_c = k+c, z_c = 2k+c, u_c = 3k+c, color(v) = v % k.
    Arcs:
      y_a -> h_b, h_a -> u_b, u_a -> y_b, z_a -> y_b  (all a != b)
      Transitive (or any) tournament on y_0..y_{k-1}: y_a -> y_b for a < b
      Directed C_k on z_0..z_{k-1}: z_a -> z_{(a+1)%k}
      h_a -> z_{(a+1)%k}
    """
    n = 4 * k
    adj_out = [set() for _ in range(n)]
    adj_in = [set() for _ in range(n)]
    colors = [v % k for v in range(n)]

    def add(u, v):
        assert u != v and colors[u] != colors[v]
        adj_out[u].add(v)
        adj_in[v].add(u)

    for a in range(k):
        for b in range(k):
            if a != b:
                add(k + a, b)           # y_a -> h_b
                add(a, 3 * k + b)       # h_a -> u_b
                add(3 * k + a, k + b)   # u_a -> y_b
                add(2 * k + a, k + b)   # z_a -> y_b
            if a < b:
                add(k + a, k + b)       # T_k on y_0..y_{k-1}
        nxt = (a + 1) % k
        add(2 * k + a, 2 * k + nxt)     # z_a -> z_{a+1}
        add(a, 2 * k + nxt)             # h_a -> z_{a+1}

    for u in range(n):
        for v in adj_out[u]:
            assert u not in adj_out[v]
    return n, adj_out, adj_in, colors


def verify_D4k_sc(k):
    n, adj_out, adj_in, colors = build_D4k_sc(k)
    I = [set(v for v in range(n) if colors[v] == c) for c in range(k)]
    V = set(range(n))
    f = [Fraction(1, k) if v < k else Fraction(0) for v in range(n)]

    # Strong connectivity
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

    # Uniquely k-colorable: {y_0..y_{k-1}} is K_k, all other vertices adjacent to all k-1 other y_a's
    for v in range(n):
        if k <= v < 2 * k:
            continue
        c = colors[v]
        adj_v = adj_out[v] | adj_in[v]
        for a in range(k):
            if a != c:
                assert (k + a) in adj_v

    # For every pair (a, b), every external h_c, y_c, u_c forms a directed C_3 with I_a U I_b
    for a, b in combinations(range(k), 2):
        for c in range(k):
            if c in (a, b):
                continue
            assert (3 * k + a in adj_out[c]) and (k + b in adj_out[3 * k + a]) and (c in adj_out[k + b])
            assert (a in adj_out[k + c]) and (3 * k + b in adj_out[a]) and (k + c in adj_out[3 * k + b])
            assert (k + a in adj_out[3 * k + c]) and (b in adj_out[k + a]) and (3 * k + c in adj_out[b])

    # Check all pair-lifts and singleton-lifts (H is a subset of {z_c}, size <= k-1)
    all_covs = []
    for a, b in combinations(range(k), 2):
        S = I[a] | I[b]
        H = V - closed_out(adj_out, S)
        assert H <= {2 * k + c for c in range(k) if c not in (a, b)}
        for QH in all_qks(n, adj_out, adj_in, H):
            S_prime = S - closed_out(adj_out, QH)
            for KS in all_1kernels(adj_out, adj_in, S_prime):
                Q = frozenset(QH | KS)
                assert is_qk(n, adj_out, Q)
                cov = closed_out(adj_out, Q)
                assert sum(f[v] for v in cov) == Fraction(2, k)
                all_covs.append(cov)

    for a in range(k):
        S = I[a]
        H = V - closed_out(adj_out, S)
        assert H <= {2 * k + c for c in range(k) if c != a}
        for QH in all_qks(n, adj_out, adj_in, H):
            S_prime = S - closed_out(adj_out, QH)
            for KS in all_1kernels(adj_out, adj_in, S_prime):
                Q = frozenset(QH | KS)
                assert is_qk(n, adj_out, Q)
                cov = closed_out(adj_out, Q)
                assert sum(f[v] for v in cov) == Fraction(1, k)
                all_covs.append(cov)

    # Independent-set lift S = {h_0..h_{k-1}}: Q = {h_0, y_0} covers weight 1!
    Q_good = frozenset({0, k})
    assert is_qk(n, adj_out, Q_good)
    assert sum(f[v] for v in closed_out(adj_out, Q_good)) == 1
    print(f"[PASS] D_{{4*{k}}}^SC (n={n}, chi={k}, SC, uniquely {k}-colorable): "
          f"all pair-lifts = 2/{k}, all singleton-lifts = 1/{k}, while Q={{h_0, y_0}} achieves 1.")


def main():
    verify_D20(strongly_connected=False)
    verify_D20(strongly_connected=True)
    verify_K9_kp_exp0()
    print("\n=== Verifying general-k family D_{4k}^SC for k = 5, 6, 7 ===")
    for k in (5, 6, 7):
        verify_D4k_sc(k)
    print("\nALL EXACT VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
