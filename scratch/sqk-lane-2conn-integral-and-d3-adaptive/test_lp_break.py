#!/usr/bin/env python3
"""
TEST WHETHER PARTIAL Y <-> Z ORIENTATION ON W_{26 + k} BREAKS THE ENTIRE V x S_ok LP < 1/2!!
"""
from fractions import Fraction
from probe_t2_exact import analyze_d3

def build_W_partial_YZ(k_Z, flip_frac_num, flip_frac_den):
    # Same as build_W26_plus_Z, except between Y (6 vertices) and Z (k_Z vertices),
    # for each z in Z, flip a fraction ~ flip_frac_num / flip_frac_den of arcs from Y->Z to Z->Y
    # (regularly across Y and Z so every y in Y and every z in Z has identical degree!).
    n = 26 + k_Z
    out = [set() for _ in range(n)]
    X1, X2 = [12, 14, 16], [13, 15, 17]
    Y1, Y2 = [18, 19, 20], [21, 22, 23]
    Y = Y1 + Y2
    h0, h1 = 24, 25
    Z = list(range(26, 26 + k_Z))
    non_edges = set()
    for u in range(3):
        for j in range(3):
            non_edges.add((u, 3 + 3*u + j))
    for x in X1:
        for y in Y1: non_edges.add((x, y))
    for x in X2:
        for y in Y2: non_edges.add((x, y))
    for m in [3, 6, 9]: non_edges.add((h0, m))
    for m in [4, 7, 10]: non_edges.add((h1, m))
    def ne(a, b): return (a, b) in non_edges or (b, a) in non_edges
    def add(a, b):
        assert not ne(a, b) and a != b and a not in out[b]
        out[a].add(b)

    add(0, 1); add(1, 2); add(2, 0)
    for u in range(3):
        x0, x1 = 12+2*u, 13+2*u
        add(x0, u); add(x1, u)
        add(x0, (u+1)%3); add(x1, (u+1)%3)
        add((u+2)%3, x0); add((u+2)%3, x1)
    for u in range(3):
        for y in Y: add(u, y)
    for x in X1:
        for y in Y2: add(x, y)
    for x in X2:
        for y in Y1: add(x, y)
    for grp in [X1, X2, Y1, Y2]:
        add(grp[0], grp[1]); add(grp[1], grp[2]); add(grp[2], grp[0])
    for i in range(3):
        add(X2[i], X1[i])
        add(X1[i], X2[(i+1)%3])
        add(X2[(i+2)%3], X1[i])
    for i in range(3):
        for j in range(3):
            if (i + j) % 2 == 0: add(Y1[i], Y2[j])
            else: add(Y2[j], Y1[i])
    for u in range(3):
        m0, m1, m2 = 3+3*u, 4+3*u, 5+3*u
        x0, x1 = 12+2*u, 13+2*u
        add(m0, m1); add(m1, m2); add(m2, m0)
        add(m0, x0); add(x0, m1); add(x0, m2)
        add(m2, x1); add(x1, m0); add(x1, m1)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            add(m, (u+1)%3)
            add((u+2)%3, m)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for x in X1 + X2:
                if x not in (12+2*u, 13+2*u): add(x, m)
    for u in range(3):
        for j in range(3):
            m = 3 + 3*u + j
            for y in Y1: add(m, y)
            for y in Y2: add(y, m)
    for u in range(3):
        v = (u+1)%3
        for i in range(3):
            for j in range(3):
                add(3+3*u+i, 3+3*v+j)
    add(h0, h1)
    for h in [h0, h1]:
        for u in range(3): add(h, u)
        for x in X1 + X2: add(h, x)
        for m in range(3, 12):
            if not ne(h, m): add(h, m)
        for y in Y:
            if (h == h0 and y in (Y2[0], Y2[1])) or (h == h1 and y in (Y2[1], Y2[2])):
                add(h, y)
            else:
                add(y, h)
    # Z regular tournament (k_Z odd)
    for i in range(k_Z):
        for j in range(i + 1, k_Z):
            if ((j - i) % k_Z) <= (k_Z - 1) // 2: add(Z[i], Z[j])
            else: add(Z[j], Z[i])
    for idx_z, z in enumerate(Z):
        for u in range(3): add(z, u)
        for x in X1 + X2: add(z, x)
        for m in range(3, 12): add(z, m)
        add(z, h0); add(z, h1)
        # Between Y and z: flip exactly `flip_frac_num` out of `flip_frac_den` arcs to z -> y
        # If flip_frac_den == 6: each z beats `flip_frac_num` vertices of Y, cyclically!
        for idx_y, y in enumerate(Y):
            if ((idx_z + idx_y) % flip_frac_den) < flip_frac_num:
                add(z, y)
            else:
                add(y, z)
    return n, out

# Test k_Z = 69 (divisible by 3, odd), flip 1/6 (so each z beats 1 of 6 Y's, loses to 5 of 6 Y's)!
# Net Y -> Z is (5 - 1)/6 = 2/3, so C_{+-} = (2/3) * 9 W_Z = 6 W_Z!!
# Wait: at flip 1/6, net is 2/3 -> 6 W_Z = P_+, so we want slightly LESS flip: say 1/7 or 1/8!
for k_Z, num, den in [(69, 1, 6), (71, 1, 7), (73, 1, 7), (49, 1, 7), (43, 1, 7), (37, 1, 7), (35, 1, 7)]:
    n, out = build_W_partial_YZ(k_Z, num, den)
    dig, inn, M, B, S_ok, T = analyze_d3(n, out, check_assert=False)
    viols = [(u, b) for u in range(n) for b in B[u] if len(M[u] & inn[b]) == 0]
    if viols:
        print(f"k_Z={k_Z} ({num}/{den}): bcov_viols={len(viols)} sample={viols[:5]}")
        continue
    def Fh(v, s):
        if v == s or v in out[s]: return Fraction(1, 2)
        if v in M[s]: return Fraction(0)
        return Fraction(-1, 2)
    # Test weight w: w_T = 4, w_Y = 3, w_Z = W_Z / k_Z
    # Pick W_Z = 13.05 (so 261/20)
    w = [Fraction(0)] * n
    for u in [0, 1, 2]: w[u] = Fraction(4)
    for y in range(18, 24): w[y] = Fraction(3)
    for z in range(26, 26 + k_Z): w[z] = Fraction(261, 20 * k_Z)
    W = sum(w)
    max_sc = None
    best_s = None
    for s in S_ok:
        sc = sum(w[v] * Fh(v, s) for v in range(n))
        if max_sc is None or sc > max_sc:
            max_sc = sc
            best_s = s
    print(f"n={n} (k_Z={k_Z}, flip={num}/{den}): dig={dig}, bcov=0, T={T}, MAX_{{s in S_ok}} w^T F e_s = {float(max_sc):.6f} (at s={best_s}), cov={float(Fraction(1,2) + max_sc/W):.6f}")
    if max_sc < 0:
        print(f"  *** JACKPOT!! FULL V x S_ok LP < 1/2 REFUTED AT n={n}!! EXACT max_sc = {max_sc} < 0!! ***")
