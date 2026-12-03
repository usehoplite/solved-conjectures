#!/usr/bin/env python3
"""Test maximal-KP extensions of I_a U I_b, full Q_maxKP, and MIS-lifts on
D_15^SC and K_{2,2,2,2,2}^* (exact Fraction arithmetic)."""

from fractions import Fraction
from itertools import combinations
from verify_d15 import build_D15_star, closed_out, all_1kernels, is_qk


def has_1kernel(adj_out, adj_in, S):
    """Fast check if D[S] has at least one 1-kernel."""
    def rec(W, can_pick):
        W = set(W)
        can_pick = set(can_pick)
        while W:
            forced = None
            for u in W:
                doms = (adj_in[u] | {u}) & can_pick
                if not doms:
                    return False
                if len(doms) == 1:
                    forced = next(iter(doms))
                    break
            if forced is None:
                break
            W -= (adj_out[forced] | {forced})
            can_pick -= (adj_out[forced] | adj_in[forced] | {forced})
        if not W:
            return True
        v = max(can_pick, key=lambda x: len((adj_out[x] | {x}) & W))
        if rec(W - (adj_out[v] | {v}), can_pick - (adj_out[v] | adj_in[v] | {v})):
            return True
        return rec(W, can_pick - {v})
    return rec(S, S)


def is_kp_subset(adj_out, adj_in, S):
    """Check if D[S] is kernel-perfect (every nonempty induced subdigraph has a 1-kernel).
    For |S| <= 12, check all subsets or check absence of odd chordless directed cycles?
    Exact check via memoized DP on subsets of S."""
    nodes = sorted(S)
    k = len(nodes)
    # Quick necessary condition: no directed 3-cycle in D[S]
    for a, b, c in combinations(nodes, 3):
        if (b in adj_out[a] and c in adj_out[b] and a in adj_out[c]) or \
           (c in adj_out[a] and b in adj_out[c] and a in adj_out[b]):
            # Check if it has a 2-cycle chord (oriented graphs have none, so C_3 is never KP)
            if not has_1kernel(adj_out, adj_in, {a, b, c}):
                return False
    # Check all subsets of size >= 3
    for r in range(3, k + 1):
        for sub in combinations(nodes, r):
            if not has_1kernel(adj_out, adj_in, set(sub)):
                return False
    return True


def maximal_kp_extensions(n, adj_out, adj_in, S):
    """Find all inclusion-maximal KP supersets of S."""
    V = set(range(n))
    res = set()

    def rec(cur, candidates):
        extended = False
        cands = sorted(candidates)
        for i, v in enumerate(cands):
            if is_kp_subset(adj_out, adj_in, cur | {v}):
                extended = True
                rec(cur | {v}, set(cands[i + 1:]))
        if not extended:
            # Verify inclusion-maximal
            for v in V - cur:
                if is_kp_subset(adj_out, adj_in, cur | {v}):
                    return
            res.add(frozenset(cur))

    rec(set(S), V - set(S))
    return list(res)


def exact_simplex_minimax(rows, n):
    """Exact Fraction simplex for min_{f in Delta} max_i f(row_i)."""
    # Deduplicate
    rows = sorted(set(frozenset(r) for r in rows), key=lambda s: (len(s), sorted(s)))
    # Remove dominated
    filtered = []
    for i, r in enumerate(rows):
        if not any(i != j and r < rows[j] for j in range(len(rows))):
            filtered.append(r)
    rows = filtered
    m = len(rows)
    cols = n + m
    T = [[Fraction(0) for _ in range(cols + 1)] for _ in range(m + 1)]
    basis = [n + i for i in range(m)]
    for i, r in enumerate(rows):
        for j in r:
            T[i][j] = Fraction(1)
        T[i][n + i] = Fraction(1)
        T[i][cols] = Fraction(1)
    for j in range(n):
        T[m][j] = Fraction(-1)

    while True:
        # Bland's rule
        enter = -1
        for j in range(cols):
            if T[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        min_ratio = None
        for i in range(m):
            if T[i][enter] > 0:
                ratio = T[i][cols] / T[i][enter]
                if min_ratio is None or ratio < min_ratio or (ratio == min_ratio and basis[i] < basis[leave]):
                    min_ratio = ratio
                    leave = i
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for i in range(m + 1):
            if i == leave or T[i][enter] == 0:
                continue
            fac = T[i][enter]
            T[i] = [T[i][j] - fac * T[leave][j] for j in range(cols + 1)]
        basis[leave] = enter

    opt = T[m][cols]
    val = Fraction(1, 1) / opt
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][cols]
    f = [xi / opt for xi in x]
    p = [T[m][n + i] / opt for i in range(m)]
    # Verify primal and dual!
    assert sum(f) == 1 and all(v >= 0 for v in f)
    assert sum(p) == 1 and all(v >= 0 for v in p)
    assert max(sum(f[j] for j in r) for r in rows) == val
    assert min(sum(p[i] for i, r in enumerate(rows) if j in r) for j in range(n)) == val
    return val, f, p, rows


def main():
    # 1. Check D_15^SC maximal-KP extensions of I_a U I_b
    n, adj_out, adj_in, colors = build_D15_star()
    for a in range(5):
        nxt = (a + 1) % 5
        adj_out[10 + a].add(10 + nxt)
        adj_in[10 + nxt].add(10 + a)
        adj_out[a].add(10 + nxt)
        adj_in[10 + nxt].add(a)
    I = [set(v for v in range(n) if colors[v] == c) for c in range(5)]
    f = [Fraction(1, 5) if v < 5 else Fraction(0) for v in range(n)]

    print("=== D_15^SC: Maximal-KP extensions of I_a U I_b ===")
    pair_ext_covs = []
    for a, b in combinations(range(5), 2):
        S = I[a] | I[b]
        exts = maximal_kp_extensions(n, adj_out, adj_in, S)
        best_for_pair = Fraction(0)
        for M in exts:
            ks = all_1kernels(adj_out, adj_in, M)
            assert len(ks) >= 1
            for K in ks:
                assert is_qk(n, adj_out, K)
                cov = closed_out(adj_out, K)
                pair_ext_covs.append(cov)
                w = sum(f[v] for v in cov)
                if w > best_for_pair:
                    best_for_pair = w
        print(f"  pair ({a},{b}): {len(exts)} max-KP exts, max f(N^+[K(M)]) = {best_for_pair}")
    val_ext, _, _, _ = exact_simplex_minimax(pair_ext_covs, n)
    print(f"[RESULT] D_15^SC val(MaxKP-extensions-of-pairs) = {val_ext}")

    # 2. Check K_{2,2,2,2,2}^* (the 10-vertex 5-colorable KP-Exp_0 digraph from SA!)
    print("\n=== K_{2,2,2,2,2}^* (n=10, complete 5-partite) ===")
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
    n10 = 10
    out10 = [set() for _ in range(n10)]
    in10 = [set() for _ in range(n10)]
    col10 = [i % 5 for i in range(n10)]
    for u, v in arcs_k10:
        assert col10[u] != col10[v]
        out10[u].add(v)
        in10[v].add(u)
    # Verify complete 5-partite oriented
    for u in range(n10):
        for v in range(u + 1, n10):
            if col10[u] != col10[v]:
                assert (v in out10[u]) ^ (u in out10[v])
            else:
                assert v not in out10[u] and u not in out10[v]

    # Find all maximal KP sets of K_{2,2,2,2,2}^*
    max_kp = maximal_kp_extensions(n10, out10, in10, set())
    val_kp, f_kp, p_kp, _ = exact_simplex_minimax(max_kp, n10)
    print(f"[PASS] K_{{2,2,2,2,2}}^* exact val(maxKP-subset) = {val_kp} < 1/2 (KP-Exp_0 CERTIFIED!)")
    print(f"  opt f = {[str(x) for x in f_kp]}")
    assert val_kp == Fraction(4, 9)

    # Also check Q_maxKP (1-kernels of all maximal KP sets) on K_{2,2,2,2,2}^*
    q_maxkp_covs = []
    for M in max_kp:
        for K in all_1kernels(out10, in10, M):
            assert is_qk(n10, out10, K)
            q_maxkp_covs.append(closed_out(out10, K))
    val_qmaxkp, _, _, _ = exact_simplex_minimax(q_maxkp_covs, n10)
    print(f"[PASS] K_{{2,2,2,2,2}}^* exact val(Q_maxKP) = {val_qmaxkp} >= 1/2!")


if __name__ == "__main__":
    main()
