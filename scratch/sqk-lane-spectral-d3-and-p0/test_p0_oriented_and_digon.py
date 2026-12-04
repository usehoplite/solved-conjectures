#!/usr/bin/env python3
"""
1. Verify our exact n=6 semicomplete-with-digons counterexample to BOTH P0 and R0 (and check R1!).
   Even better: verify the infinite family SC_{2k} (k >= 3) where P0 = R0 = 1/k -> 0!
2. Inspect why P0 = 1/2 was attained on general oriented digraphs.
"""
from fractions import Fraction

def kings_of(n, out, verts):
    vset = set(verts)
    ks = []
    for u in verts:
        ou = out[u] & vset
        r2 = {u} | ou
        for y in ou: r2 |= (out[y] & vset)
        if r2 == vset: ks.append(u)
    return ks

def test_SC_2k(k):
    # Vertices: 0..k-1 = digon clique C (weight 1 each)
    #           k..2k-1 = zero-weight vertices y_0..y_{k-1} (weight 0 each)
    # Arcs:
    #   - Digon between all pairs in C
    #   - Digon between all pairs in Y
    #   - For each i in 0..k-1:
    #       y_i -> i (strictly!)
    #       j -> y_i (strictly!) for all j in C \ {i}
    n = 2 * k
    out = [set() for _ in range(n)]
    w = [1] * k + [0] * k
    W = sum(w)
    for i in range(k):
        for j in range(k):
            if i != j:
                out[i].add(j)
                out[k + i].add(k + j)
    for i in range(k):
        out[k + i].add(i)
        for j in range(k):
            if j != i:
                out[j].add(k + i)
    # Verify semicomplete
    for i in range(n):
        for j in range(i + 1, n):
            assert (j in out[i]) or (i in out[j])

    # Compute best_lift(v) for each v
    best_lifts = []
    for v in range(n):
        H = [u for u in range(n) if u != v and u not in out[v]]
        if not H:
            best_lifts.append(Fraction(1))
        else:
            WH = sum(w[u] for u in H)
            ks = kings_of(n, out, H)
            bl = Fraction(0)
            for q in ks:
                cH = w[q] + sum(w[u] for u in (out[q] & set(H)))
                if 2 * cH >= WH:
                    cD = Fraction(w[q] + sum(w[u] for u in out[q]), W)
                    if cD > bl: bl = cD
            best_lifts.append(bl)

    p0 = sum(Fraction(w[v], W) * best_lifts[v] for v in range(n))
    r0 = max(best_lifts[v] for v in range(n) if w[v] > 0)
    # Check R1: max-cov king k* of D is any i in C (covers 100% of W!)
    # N^+[0] = C U (Y \ {y_0})! Notice y_1 in N^+[0] has best_lift(y_1) = 1!
    # So R1 STILL SUCCEEDS (= 1) on SC_{2k}, while BOTH P0 and R0 = 1/k -> 0!
    kstar = 0
    r1 = max(best_lifts[v] for v in ({kstar} | out[kstar]))
    ex = max(best_lifts)
    print(f"SC_{2*k} (n={n}, semicomplete w/ digons): P0 = {p0}, R0 = {r0}, R1 = {r1}, Exist-CL = {ex}")
    return p0, r0, r1, ex

for k in [3, 4, 5, 10]:
    test_SC_2k(k)
