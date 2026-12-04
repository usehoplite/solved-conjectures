#!/usr/bin/env python3
"""
Exact 26-vertex W26_noncop + Z (k_Y2 vertices) refuting BOTH full-H copositivity AND
the entire 2-vector adaptive cone {a * w_S + b * mu : a, b >= 0} in exact Fraction arithmetic!
Also inspect optimal LP strategy p* on W26_noncop and W_{26+k}_noncop!
"""
from fractions import Fraction
from probe_t2_exact import analyze_d3, solve_lp_exact_with_strategy

def build_W26_plus_Z(k_Y2=0):
    # 0..2: T
    # 3..11: M(0)={3,4,5}, M(1)={6,7,8}, M(2)={9,10,11}
    # 12..17: X1={12,14,16}, X2={13,15,17}
    # 18..23: Y1={18,19,20}, Y2={21,22,23}
    # 24, 25: h0 (M={3,6,9}), h1 (M={4,7,10})
    # 26..26+k_Y2-1: Z (Y_II)
    n = 26 + k_Y2
    out = [set() for _ in range(n)]
    X1, X2 = [12, 14, 16], [13, 15, 17]
    Y1, Y2 = [18, 19, 20], [21, 22, 23]
    h0, h1 = 24, 25
    Z = list(range(26, 26 + k_Y2))
    non_edges = set()
    for u in range(3):
        for j in range(3):
            non_edges.add((u, 3 + 3*u + j))
    for x in X1:
        for y in Y1:
            non_edges.add((x, y))
    for x in X2:
        for y in Y2:
            non_edges.add((x, y))
    for m in [3, 6, 9]:
        non_edges.add((h0, m))
    for m in [4, 7, 10]:
        non_edges.add((h1, m))
    def ne(a, b):
        return (a, b) in non_edges or (b, a) in non_edges
    def add(a, b):
        assert not ne(a, b) and a != b
        assert a not in out[b], f"digon {a}<->{b}"
        out[a].add(b)

    # T = 0->1->2->0
    add(0, 1); add(1, 2); add(2, 0)
    # T vs X
    for u in range(3):
        x0, x1 = 12+2*u, 13+2*u
        add(x0, u); add(x1, u)
        add(x0, (u+1)%3); add(x1, (u+1)%3)
        add((u+2)%3, x0); add((u+2)%3, x1)
    # T -> Y1 U Y2
    for u in range(3):
        for y in Y1 + Y2:
            add(u, y)
    # X1 -> Y2, X2 -> Y1
    for x in X1:
        for y in Y2:
            add(x, y)
    for x in X2:
        for y in Y1:
            add(x, y)
    # Internal 3-cycles on X1, X2, Y1, Y2
    for grp in [X1, X2, Y1, Y2]:
        add(grp[0], grp[1]); add(grp[1], grp[2]); add(grp[2], grp[0])
    # X1 vs X2
    for i in range(3):
        add(X2[i], X1[i])
        add(X1[i], X2[(i+1)%3])
        add(X2[(i+2)%3], X1[i])
    # Y1 vs Y2
    for i in range(3):
        for j in range(3):
            if (i + j) % 2 == 0:
                add(Y1[i], Y2[j])
            else:
                add(Y2[j], Y1[i])
    # M(u) internal 3-cycles and M(u) vs B(u)
    for u in range(3):
        m0, m1, m2 = 3+3*u, 4+3*u, 5+3*u
        x0, x1 = 12+2*u, 13+2*u
        add(m0, m1); add(m1, m2); add(m2, m0)
        add(m0, x0); add(x0, m1); add(x0, m2)
        add(m2, x1); add(x1, m0); add(x1, m1)
    # M(u) vs T \ {u}
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            add(m, (u+1)%3)
            add((u+2)%3, m)
    # X \ B(u) -> M(u)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for x in X1 + X2:
                if x not in (12+2*u, 13+2*u):
                    add(x, m)
    # M(u) -> Y1 and Y2 -> M(u)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for y in Y1: add(m, y)
            for y in Y2: add(y, m)
    # M(u) -> M((u+1)%3)
    for u in range(3):
        v = (u+1)%3
        for i in range(3):
            for j in range(3):
                add(3+3*u+i, 3+3*v+j)
    # h0, h1 beat everything they are adjacent to (except Y1/Y2? Let h0, h1 beat T, X, M_adj, Y, Z, and h0 -> h1;
    # wait: if h0, h1 beat everything, check if anyone has h0 or h1 as blocker!
    # Put Y1 -> h0, h1 so u in T reaches h0, h1 in 2 steps via Y1, m in M reaches h0, h1 in 2 steps via Y1,
    # x in X2 reaches h0, h1 via Y1, x in X1 reaches h0, h1 via Y2 -> Y1? No, x in X1 -> Y2 -> h0, h1!
    # So Y1 U Y2 -> {h0, h1}, and {h0, h1} -> T, X, M_adj, Z! And h0 -> h1!
    add(h0, h1)
    for h in [h0, h1]:
        for u in range(3): add(h, u)
        for x in X1 + X2: add(h, x)
        for m in range(3, 12):
            if not ne(h, m):
                add(h, m)
        for y in Y1 + Y2:
            add(h, y) if ((h == h0 and y == Y2[0]) or (h == h1 and y == Y2[1])) else add(y, h)
    if k_Y2 > 0:
        for i in range(k_Y2):
            for j in range(i + 1, k_Y2):
                if ((j - i) % k_Y2) <= (k_Y2 - 1) // 2:
                    add(Z[i], Z[j])
                else:
                    add(Z[j], Z[i])
        for z in Z:
            for u in range(3): add(z, u)
            for x in X1 + X2: add(z, x)
            for m in range(3, 12): add(z, m)
            for y in Y1 + Y2: add(y, z)
            add(z, h0); add(z, h1)
    return n, out

for k_Y2 in [0, 5, 11, 21, 31]:
    n, out = build_W26_plus_Z(k_Y2)
    dig, inn, M, B, S_ok, T = analyze_d3(n, out, check_assert=True)
    Sset = set(S_ok)
    def Fh(v, s):
        if v == s or v in out[s]: return Fraction(1, 2)
        if v in M[s]: return Fraction(0)
        return Fraction(-1, 2)
    beta = {u: {b: Fraction(1, len(B[u])) for b in B[u]} for u in T}
    Q = [[Fh(v, u) if u in Sset else sum(beta[u][b] * Fh(v, b) for b in beta[u])
          for u in range(n)] for v in range(n)]
    H = [[Q[i][j] + Q[j][i] for j in range(n)] for i in range(n)]

    w = [Fraction(0)] * n
    for u in [0, 1, 2]: w[u] = Fraction(4)
    for y in range(18, 24): w[y] = Fraction(3)
    if k_Y2 > 0:
        for z in range(26, 26 + k_Y2): w[z] = Fraction(53, 4 * k_Y2)
    val_H = sum(w[i] * H[i][j] * w[j] for i in range(n) for j in range(n))
    lam_S = {s: w[s] for s in S_ok}
    lam_T = {s: Fraction(0) for s in S_ok}
    for u in T:
        for b in B[u]:
            lam_T[b] += w[u] / len(B[u])
    f1 = sum(w[v] * Fh(v, s) * lam_S[s] for v in range(n) for s in S_ok)
    f2 = sum(w[v] * Fh(v, s) * lam_T[s] for v in range(n) for s in S_ok)
    print(f"W_{n} (k_Y2={k_Y2}): dig={dig}, |S_ok|={len(S_ok)}, T={T}")
    print(f"  w^T H w = {val_H} ({float(val_H):.4f})")
    print(f"  f1 = w^T F w_S = {f1} ({float(f1):.4f})  |  f2 = w^T F mu = {f2} ({float(f2):.4f})")
    # Check best single s in S_ok for this w!
    scores = [(sum(w[v] * Fh(v, s) for v in range(n)), s) for s in S_ok]
    scores.sort(reverse=True)
    print(f"  Top 3 vertices in S_ok for this w: {[(s, float(sc)) for sc, s in scores[:3]]}")
    if k_Y2 == 0:
        A_mat = [[Fh(v, s) + Fraction(1, 2) for s in S_ok] for v in range(n)]
        lp_val, p_opt, w_opt = solve_lp_exact_with_strategy(A_mat)
        print(f"  Exact V x S_ok LP on W26 = {lp_val} ({float(lp_val):.6f})")
        supp_p = [(S_ok[j], p_opt[j]) for j in range(len(S_ok)) if p_opt[j] > 0]
        print(f"  LP p* support: {[(s, str(p)) for s, p in supp_p]}")
