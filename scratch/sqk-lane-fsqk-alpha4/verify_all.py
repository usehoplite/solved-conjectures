#!/usr/bin/env python3
"""Exact Fraction verification suite for Lane 30 (sqk-lane-fsqk-alpha4)."""

from fractions import Fraction
import itertools
import random


def closed_out(n, out, S):
    res = set(S)
    for u in S:
        res |= out[u]
    return res


def dom2(n, out, S):
    d1 = closed_out(n, out, S)
    d2 = set(d1)
    for u in d1:
        d2 |= out[u]
    return d2


def build_adj(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def is_source_free(n, inn):
    return all(len(inn[v]) >= 1 for v in range(n))


def is_indep(out, S):
    S = set(S)
    return all(not (out[u] & S) for u in S)


def all_indep_sets(n, out, max_sz=None):
    adj = [out[u] | {v for v in range(n) if u in out[v]} | {u} for u in range(n)]
    res = []
    def dfs(cur, start):
        if cur:
            res.append(tuple(cur))
        if max_sz is not None and len(cur) >= max_sz:
            return
        for v in range(start, n):
            if all(v not in adj[u] for u in cur):
                cur.append(v)
                dfs(cur, v + 1)
                cur.pop()
    dfs([], 0)
    return res


def alpha_digraph(n, out):
    return max(len(s) for s in all_indep_sets(n, out))


def all_qks(n, out, max_sz=None):
    qks = []
    for s in all_indep_sets(n, out, max_sz):
        if len(dom2(n, out, s)) == n:
            qks.append(s)
    return qks


def has_kernel(n, out, max_sz=None):
    for s in all_indep_sets(n, out, max_sz):
        if len(closed_out(n, out, s)) == n:
            return True
    return False


def exact_fsqk_lp(m, col_masks):
    """
    Exact rational simplex (Bland's rule) for:
      val = min_{mu in Delta} max_i (A mu)_i = max_{w in Delta} min_j (w^T A)_j.
    Returns (val, primal_mu, dual_w) all as exact Fractions, and verifies complementary optimality.
    """
    k = len(col_masks)
    assert k > 0
    # Solve max sum y_j s.t. A y <= 1, y >= 0.
    cols_tot = k + m + 1
    T = [[Fraction(0) for _ in range(cols_tot)] for _ in range(m + 1)]
    for i in range(m):
        for j in range(k):
            if (col_masks[j] >> i) & 1:
                T[i][j] = Fraction(1)
        T[i][k + i] = Fraction(1)
        T[i][cols_tot - 1] = Fraction(1)
    for j in range(k):
        T[m][j] = Fraction(-1)
    basis = [k + i for i in range(m)]
    while True:
        piv_c = -1
        for c in range(k + m):
            if T[m][c] < 0:
                piv_c = c
                break
        if piv_c == -1:
            break
        piv_r = -1
        best_ratio = None
        for r in range(m):
            if T[r][piv_c] > 0:
                ratio = T[r][cols_tot - 1] / T[r][piv_c]
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    piv_r = r
        assert piv_r != -1
        piv = T[piv_r][piv_c]
        T[piv_r] = [x / piv for x in T[piv_r]]
        for r in range(m + 1):
            if r == piv_r or T[r][piv_c] == 0:
                continue
            f = T[r][piv_c]
            T[r] = [T[r][c] - f * T[piv_r][c] for c in range(cols_tot)]
        basis[piv_r] = piv_c
    obj = T[m][cols_tot - 1]
    y = [Fraction(0)] * k
    for r in range(m):
        if basis[r] < k:
            y[basis[r]] = T[r][cols_tot - 1]
    mu = [yj / obj for yj in y]
    # Dual variables are the reduced costs of slack variables k..k+m-1 divided by obj
    w = [T[m][k + i] / obj for i in range(m)]
    val = Fraction(1) / obj

    # Independent exact primal + dual verification
    assert sum(mu) == 1 and all(x >= 0 for x in mu)
    assert sum(w) == 1 and all(x >= 0 for x in w)
    max_row = max(sum(mu[j] for j in range(k) if (col_masks[j] >> i) & 1) for i in range(m))
    min_col = min(sum(w[i] for i in range(m) if (col_masks[j] >> i) & 1) for j in range(k))
    assert max_row == val and min_col == val, f"Primal/dual mismatch: {max_row} vs {min_col} vs {val}"
    return val, mu, w


def qk_masks(qks):
    res = []
    for q in qks:
        m = 0
        for v in q:
            m |= (1 << v)
        res.append(m)
    return res


def hplus_masks(n, out, qks):
    res = []
    for q in qks:
        cov = closed_out(n, out, q)
        m = 0
        for v in q:
            m |= (1 << v)
        for v in range(n):
            if v not in cov:
                m |= (1 << (n + v))
        res.append(m)
    return res


def count_disjoint_masks(masks):
    c = 0
    for i in range(len(masks)):
        for j in range(i + 1, len(masks)):
            if (masks[i] & masks[j]) == 0:
                c += 1
    return c


def verify_target1():
    print("=== [1] Target 1: Two Disjoint QKs for ALL alpha(D) <= 3 ===")
    # (a) Verify n=6 witness where a SINGLE size-3 QK {0,1,2} has 0 disjoint QKs, yet D has 5 disjoint pairs
    n = 6
    arcs = [(0,4),(0,5),(1,5),(3,0),(3,4),(4,1),(4,5),(5,2),(5,3)]
    out, inn = build_adj(n, arcs)
    assert is_source_free(n, inn)
    assert alpha_digraph(n, out) == 3
    qks = all_qks(n, out, 3)
    masks = qk_masks(qks)
    assert (0, 1, 2) in qks
    avoid_012 = [q for q in qks if not (set(q) & {0, 1, 2})]
    assert len(avoid_012) == 0
    disj = count_disjoint_masks(masks)
    small = [q for q in qks if len(q) <= 2]
    assert disj == 5 and len(small) == 5
    print(f"  PASS: n=6 oriented alpha=3 witness: Q={{0,1,2}} has 0 disjoint QKs, yet |small QKs|={len(small)}, total disj={disj}.")

    # (b) Verify on 300 random alpha(D) <= 3 sf digraphs (oriented & digons, n=4..8)
    rng = random.Random(202601)
    checked = 0
    for digons in [False, True]:
        for nn in range(4, 9):
            cnt = 0
            while cnt < 30:
                a = []
                for u in range(nn):
                    for v in range(u + 1, nn):
                        r = rng.randrange(4 if digons else 3)
                        if r == 0: a.append((u, v))
                        elif r == 1: a.append((v, u))
                        elif digons and r == 2: a.append((u, v)); a.append((v, u))
                o, i = build_adj(nn, a)
                if not is_source_free(nn, i) or alpha_digraph(nn, o) > 3:
                    continue
                qs = all_qks(nn, o, 3)
                assert count_disjoint_masks(qk_masks(qs)) >= 1
                cnt += 1
                checked += 1
    print(f"  PASS: {checked}/{checked} random alpha(D)<=3 sf digraphs (oriented & digon-allowed, n=4..8) have >= 1 disjoint QK pair.")


def verify_target2():
    print("\n=== [2] Target 2: val_FSQK(D) <= 1/2 for ALL alpha(D) <= 4 & Sharpness at alpha = 5 ===")
    # (a) Verify exact sharpness at alpha = 5: K_5 with all 10 triangles
    k5_tris = list(itertools.combinations(range(5), 3))
    masks_k5 = qk_masks(k5_tris)
    # Verify singleton & pair avoidance
    for v in range(5):
        assert any(((m >> v) & 1) == 0 for m in masks_k5)
    for u, v in itertools.combinations(range(5), 2):
        pm = (1 << u) | (1 << v)
        assert any((m & pm) == 0 for m in masks_k5)
    val_k5, mu_k5, w_k5 = exact_fsqk_lp(5, masks_k5)
    assert val_k5 == Fraction(3, 5)
    print(f"  PASS: K_5 + all 10 triangles (K_6-free, singleton+pair avoidance) has exact val = {val_k5} > 1/2 (dual w = {[str(x) for x in w_k5]}).")

    # (b) Verify exact Fraction val_FSQK(D) <= 1/2 AND constructive dual proof on 200 random alpha(D) <= 4 sf digraphs
    rng = random.Random(202602)
    checked = 0
    max_val = Fraction(0)
    for digons in [False, True]:
        for nn in range(5, 9):
            cnt = 0
            while cnt < 25:
                a = []
                for u in range(nn):
                    for v in range(u + 1, nn):
                        r = rng.randrange(4 if digons else 3)
                        if r == 0: a.append((u, v))
                        elif r == 1: a.append((v, u))
                        elif digons and r == 2: a.append((u, v)); a.append((v, u))
                o, i = build_adj(nn, a)
                if not is_source_free(nn, i) or alpha_digraph(nn, o) > 4:
                    continue
                qs = all_qks(nn, o, 4)
                ms = qk_masks(qs)
                val, mu, w = exact_fsqk_lp(nn, ms)
                assert val <= Fraction(1, 2)
                if val > max_val:
                    max_val = val
                # Also verify our 8-line dual proof directly on the optimal dual weight w!
                indep = all_indep_sets(nn, o, 4)
                Q = max(indep, key=lambda S: sum(w[v] for v in S))
                E1 = set(Q[:2])
                E2 = set(Q[2:])
                F1 = next(q for q in qs if not (set(q) & E1))
                F2 = next(q for q in qs if not (set(q) & E2))
                assert sum(w[v] for v in F1) + sum(w[v] for v in F2) <= Fraction(1)
                cnt += 1
                checked += 1
    print(f"  PASS: {checked}/{checked} random alpha(D)<=4 sf digraphs have exact val_FSQK <= 1/2 (max={max_val}), and dual partition proof verified on every optimal w.")


def verify_target3():
    print("\n=== [3] Target 3: Kernel-less alpha(H) = 2 on H+ ===")
    # (a) Exact Fraction refutation of Two Disjoint QKs in H+ at n = 9 (oriented, sf, kl, alpha = 2)
    n9 = 9
    arcs9 = [(0,2),(0,3),(0,4),(0,6),(0,8),(1,0),(1,3),(1,4),(1,5),(1,6),(2,1),(2,3),(2,5),(2,8),(3,7),(4,2),(4,3),(4,5),(4,8),(5,0),(5,7),(5,8),(6,2),(6,4),(6,5),(6,7),(7,0),(7,1),(7,2),(7,4),(8,1),(8,6),(8,7)]
    o9, i9 = build_adj(n9, arcs9)
    assert is_source_free(n9, i9)
    assert alpha_digraph(n9, o9) == 2
    assert not has_kernel(n9, o9, 2)
    qks9 = all_qks(n9, o9, 2)
    hp9 = hplus_masks(n9, o9, qks9)
    assert count_disjoint_masks(hp9) == 0
    val9, mu9, w9 = exact_fsqk_lp(2 * n9, hp9)
    assert val9 == Fraction(3, 7)
    supp9 = [(qks9[j], str(mu9[j])) for j in range(len(qks9)) if mu9[j] > 0]
    print(f"  PASS: n=9 oriented sf kl alpha=2 witness: |Q|={len(qks9)}, disj(H+)=0, exact val_FSQK(H+)={val9}, supp={supp9}.")

    # (b) Exact Fraction refutation of king-free Two Disjoint QKs in H+ at n = 14: Paley_7[E_2]
    n14 = 14
    arcs14 = []
    for i in range(7):
        for d in (1, 2, 4):
            j = (i + d) % 7
            for a in (0, 1):
                for b in (0, 1):
                    arcs14.append((2 * i + a, 2 * j + b))
    o14, i14 = build_adj(n14, arcs14)
    assert is_source_free(n14, i14)
    assert alpha_digraph(n14, o14) == 2
    assert not has_kernel(n14, o14, 2)
    qks14 = all_qks(n14, o14, 2)
    assert len(qks14) == 7 and all(len(q) == 2 for q in qks14)
    hp14 = hplus_masks(n14, o14, qks14)
    assert count_disjoint_masks(hp14) == 0
    val14, mu14, w14 = exact_fsqk_lp(2 * n14, hp14)
    assert val14 == Fraction(3, 7)
    print(f"  PASS: Paley_7[E_2] (n=14) oriented sf kl king-free alpha=2 witness: |Q|=7, kings=0, disj(H+)=0, exact val_FSQK(H+)={val14}.")

    # (c) Exact Fraction refutation of vertex Bipartisan Set supp(p) <= V_ext(H) on kernel-less alpha=2 (n=5)
    n5 = 5
    arcs5 = [(0,1),(0,2),(0,4),(1,2),(1,3),(2,3),(3,0),(4,1)]
    o5, i5 = build_adj(n5, arcs5)
    assert is_source_free(n5, i5) and alpha_digraph(n5, o5) == 2 and not has_kernel(n5, o5, 2)
    qks5 = all_qks(n5, o5, 2)
    v_ext5 = {v for q in qks5 for v in q}
    assert 1 not in v_ext5
    # Verify p = (1/3, 1/3, 0, 1/3, 0) is an exact Nash equilibrium of M[u][v] = 1[u->v] - 1[v->u]
    p5 = [Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(1, 3), Fraction(0)]
    for v in range(n5):
        payoff = sum(p5[u] * ((1 if v in o5[u] else 0) - (1 if u in o5[v] else 0)) for u in range(n5))
        assert payoff >= 0
    hp5 = hplus_masks(n5, o5, qks5)
    val5, _, _ = exact_fsqk_lp(2 * n5, hp5)
    assert val5 == Fraction(1, 3) and count_disjoint_masks(hp5) >= 1
    print(f"  PASS: n=5 kl alpha=2 witness: vertex Bipartisan Set p=(1/3,1/3,0,1/3,0) puts 1/3 on 1 not in V_ext={sorted(v_ext5)}, while full val_FSQK(H+)={val5}.")


if __name__ == "__main__":
    verify_target1()
    verify_target2()
    verify_target3()
    print("\nALL EXACT FRACTION VERIFICATIONS PASSED!")
