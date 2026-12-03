#!/usr/bin/env python3
"""Exact Fraction verification of D_15* (oriented, chi=5, rigid)
refuting Q_30, Q_30 + single-color-class lifts, all bipartite 1-kernels,
1-shifts, and maximal-bipartite extensions."""

from fractions import Fraction
from itertools import combinations


def closed_out(adj_out, S):
    res = set(S)
    for u in S:
        res |= adj_out[u]
    return res


def is_indep(adj_out, Q):
    for u in Q:
        if adj_out[u] & Q:
            return False
    return True


def is_qk(n, adj_out, Q):
    if not is_indep(adj_out, Q):
        return False
    c1 = closed_out(adj_out, Q)
    c2 = closed_out(adj_out, c1)
    return len(c2) == n


def all_1kernels(adj_out, adj_in, S):
    """Exact enumeration of ALL 1-kernels of induced subdigraph D[S]."""
    res = []

    def rec(W, can_pick, K):
        W = set(W)
        can_pick = set(can_pick)
        K = set(K)
        while W:
            forced = None
            for u in W:
                doms = (adj_in[u] | {u}) & can_pick
                if not doms:
                    return
                if len(doms) == 1:
                    forced = next(iter(doms))
                    break
            if forced is None:
                break
            K.add(forced)
            W -= (adj_out[forced] | {forced})
            can_pick -= (adj_out[forced] | adj_in[forced] | {forced})
        if not W:
            res.append(frozenset(K))
            return
        v = max(can_pick, key=lambda x: len((adj_out[x] | {x}) & W))
        rec(W - (adj_out[v] | {v}),
            can_pick - (adj_out[v] | adj_in[v] | {v}),
            K | {v})
        rec(W, can_pick - {v}, K)

    rec(S, S, set())
    return list(set(res))


def all_qks(n, adj_out, adj_in, subset=None):
    """Enumerate all QKs of D[subset] (for small subset)."""
    if subset is None:
        subset = set(range(n))
    nodes = sorted(subset)
    sub_out = {u: adj_out[u] & subset for u in nodes}
    qks = []

    def rec(idx, cur):
        if idx == len(nodes):
            c1 = set(cur)
            for u in cur:
                c1 |= sub_out[u]
            c2 = set(c1)
            for u in c1:
                c2 |= sub_out[u]
            if len(c2) == len(nodes):
                qks.append(frozenset(cur))
            return
        v = nodes[idx]
        if not (sub_out[v] & cur) and not any(v in sub_out[u] for u in cur):
            rec(idx + 1, cur | {v})
        rec(idx + 1, cur)

    rec(0, set())
    return qks


def build_D15_star():
    """15 vertices: for c in 0..4: h_c = c, y_c = 5+c, z_c = 10+c.
    Color of v is v % 5.
    Arcs:
      - y_a -> h_b for all a != b
      - z_a -> y_b for all a != b
      - Regular T_5 on {y_0..y_4}: y_a -> y_{(a+1)%5}, y_a -> y_{(a+2)%5}
    """
    n = 15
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
                add(10 + a, 5 + b)  # z_a -> y_b
        add(5 + a, 5 + (a + 1) % 5)
        add(5 + a, 5 + (a + 2) % 5)

    for u in range(n):
        for v in adj_out[u]:
            assert u not in adj_out[v], f"2-cycle ({u},{v})"

    return n, adj_out, adj_in, colors


def main():
    n, adj_out, adj_in, colors = build_D15_star()
    I = [set(v for v in range(n) if colors[v] == c) for c in range(5)]
    V = set(range(n))

    # 1. Verify chi(G) = 5 (y_0..y_4 is a K_5)
    for a in range(5):
        for b in range(a + 1, 5):
            assert (5 + b in adj_out[5 + a]) or (5 + a in adj_out[5 + b])
    print("[PASS] D_15* is oriented (0 2-cycles), properly 5-colored, and contains K_5 (so chi(G) = 5).")

    # 2. Verify every I_a is inclusion-maximal independent (0 valid 1-shifts!)
    for a in range(5):
        for v in V - I[a]:
            assert (adj_out[v] & I[a]) or (adj_in[v] & I[a]), f"{v} can shift into I_{a}"
    print("[PASS] Every color class I_a is inclusion-maximal independent (0 valid 1-shifts).")

    # 3. Verify every pair I_a U I_b is inclusion-maximal bipartite
    for a, b in combinations(range(5), 2):
        S = I[a] | I[b]
        ya, yb = 5 + a, 5 + b
        assert (yb in adj_out[ya]) or (ya in adj_out[yb])
        for v in V - S:
            adj_v = adj_out[v] | adj_in[v]
            assert ya in adj_v and yb in adj_v, f"{v} does not form triangle with y_{a}, y_{b}"
    print("[PASS] Every pair I_a U I_b is inclusion-maximal bipartite (every v outside forms a K_3 with {y_a, y_b}).")

    # 4. Exact weights f: 1/5 on h_0..h_4, 0 on y_0..y_4, z_0..z_4
    f = [Fraction(1, 5) if v < 5 else Fraction(0) for v in range(n)]
    assert sum(f) == 1

    # 5. Enumerate ALL lifts from ALL 10 pairs S = I_a U I_b (using ALL QKs of H and ALL 1-kernels of S')
    #    AND ALL lifts from ALL 5 singletons S = I_a (using ALL QKs of H and ALL 1-kernels of S')
    pair_qks = set()
    for a, b in combinations(range(5), 2):
        S = I[a] | I[b]
        H = V - closed_out(adj_out, S)
        assert H == {10 + c for c in range(5) if c not in (a, b)}
        for QH in all_qks(n, adj_out, adj_in, H):
            S_prime = S - closed_out(adj_out, QH)
            for KS in all_1kernels(adj_out, adj_in, S_prime):
                Q = frozenset(QH | KS)
                assert is_qk(n, adj_out, Q)
                pair_qks.add(Q)

    single_qks = set()
    for a in range(5):
        S = I[a]
        H = V - closed_out(adj_out, S)
        assert H == {10 + c for c in range(5) if c != a}
        for QH in all_qks(n, adj_out, adj_in, H):
            S_prime = S - closed_out(adj_out, QH)
            for KS in all_1kernels(adj_out, adj_in, S_prime):
                Q = frozenset(QH | KS)
                assert is_qk(n, adj_out, Q)
                single_qks.add(Q)

    max_pair_cov = max(sum(f[v] for v in closed_out(adj_out, Q)) for Q in pair_qks)
    max_single_cov = max(sum(f[v] for v in closed_out(adj_out, Q)) for Q in single_qks)
    print(f"[PASS] All pair-lifts (|family|={len(pair_qks)}): max f(N^+[Q]) = {max_pair_cov} (exact 2/5 < 1/2).")
    print(f"[PASS] All singleton-lifts (|family|={len(single_qks)}): max f(N^+[Q]) = {max_single_cov} (exact 1/5 < 1/2).")
    assert max_pair_cov == Fraction(2, 5)
    assert max_single_cov == Fraction(1, 5)

    for v in range(n):
        prob = sum(Fraction(1, len(pair_qks)) for Q in pair_qks if v in closed_out(adj_out, Q))
        assert prob >= Fraction(2, 5)
    print("[PASS] Dual certified: exact val(Q_30 + all_pair_lifts + all_singleton_lifts) = 2/5.")

    # 6. Full Q(D_15*) and Maximal-KP extension
    Q_star = frozenset(list(range(5)) + list(range(10, 15)))
    assert is_qk(n, adj_out, Q_star)
    assert len(closed_out(adj_out, Q_star)) == n
    print("[PASS] Full Q(D_15*) contains Q* = {z_0..z_4, h_0..h_4} covering ALL 15 vertices (val_LQK = 1).")

    M_max = V - {5 + c for c in range(5) if c not in (0, 1)}
    K_max = all_1kernels(adj_out, adj_in, M_max)
    assert K_max == [Q_star]
    print("[PASS] Maximal-KP extension of I_0 U I_1 has unique 1-kernel Q* covering weight 1.")


if __name__ == "__main__":
    main()
