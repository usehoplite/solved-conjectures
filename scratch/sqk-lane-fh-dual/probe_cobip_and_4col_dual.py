#!/usr/bin/env python3
"""Analyze exact Dual-LP deficits/surpluses on all-blocked co-bipartite and tight 4-colorable digraphs."""
from fractions import Fraction
import random
from exact_dual_lp import get_qks, qk_cov1, blockers, solve_fh_exact, analyze_dual

def make_c4_blowup(sizes, rng):
    """Co-bipartite C4-blowup: S1 = A0 U A2, S2 = A1 U A3, with A0->A1->A2->A3->A0 and tournaments inside each A_i."""
    n = sum(sizes)
    parts = []
    cur = 0
    for s in sizes:
        parts.append(list(range(cur, cur + s)))
        cur += s
    arcs = []
    # Tournaments inside each A_i
    for P in parts:
        for i in range(len(P)):
            for j in range(i + 1, len(P)):
                if rng.random() < 0.5:
                    arcs.append((P[i], P[j]))
                else:
                    arcs.append((P[j], P[i]))
    # Complete between A0 and A2 (both in S1), and between A1 and A3 (both in S2)
    for (p1, p2) in [(parts[0], parts[2]), (parts[1], parts[3])]:
        for u in p1:
            for v in p2:
                if rng.random() < 0.5:
                    arcs.append((u, v))
                else:
                    arcs.append((v, u))
    # Directed cycle A0 -> A1 -> A2 -> A3 -> A0 (partial or full)
    for k in range(4):
        for u in parts[k]:
            for v in parts[(k + 1) % 4]:
                if rng.random() < 0.7:
                    arcs.append((u, v))
    return n, arcs

def test_deficits_on_random_W(name, n, arcs, num_W=20, rng=None):
    out_m = [0] * n; in_m = [0] * n
    for u, v in arcs:
        out_m[u] |= (1 << v); in_m[v] |= (1 << u)
    qks = get_qks(n, out_m, in_m)
    covs = [qk_cov1(q, out_m) for q in qks]
    q1 = [[c for c in covs if (c >> x) & 1] for x in range(n)]
    full = (1 << n) - 1
    min_ratio = Fraction(10)
    deficit_events = 0
    for _ in range(num_W):
        W = [[Fraction(0)] * n for _ in range(n)]
        tot = Fraction(0)
        for i in range(n):
            for j in range(i + 1, n):
                w = Fraction(rng.randint(0, 5))
                W[i][j] = W[j][i] = w
                tot += w
        if tot == 0:
            continue
        sum_S = Fraction(0)
        for x in range(n):
            mx = full & ~(out_m[x] | in_m[x] | (1 << x))
            Tx = sum(W[x][y] for y in range(n) if (out_m[x] >> y) & 1) + \
                 Fraction(1, 2) * sum(W[x][y] for y in range(n) if (mx >> y) & 1)
            Sx = max(sum(W[x][y] for y in range(n) if y != x and ((c >> y) & 1)) for c in q1[x])
            if Sx < Tx:
                deficit_events += 1
            sum_S += Sx
        r = sum_S / tot
        if r < min_ratio:
            min_ratio = r
    return min_ratio, deficit_events

if __name__ == "__main__":
    rng = random.Random(101)
    print("=== 1. C4-blowup Co-Bipartite (many/all blocked) ===")
    for t in range(5):
        n, arcs = make_c4_blowup([2, 2, 2, 2], rng)
        out_m = [0] * n; in_m = [0] * n
        for u, v in arcs:
            out_m[u] |= (1 << v); in_m[v] |= (1 << u)
        b_cnt = sum(1 for x in range(n) if blockers(x, out_m, in_m) != 0)
        val, W = analyze_dual(f"C4-blowup #{t+1} (blocked={b_cnt}/{n})", n, arcs)
        mr, de = test_deficits_on_random_W(f"C4-{t}", n, arcs, 20, rng)
        print(f"  Random W check: min_ratio={float(mr):.4f}, vertex_deficits(S<T)={de}/{20*n}")

    print("\n=== 2. Tight 4-Colorable Digraphs (n=8) ===")
    found = 0
    for t in range(300):
        n = 8
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                if (i % 4) == (j % 4):
                    continue
                r = rng.random()
                if r < 0.28:
                    arcs.append((i, j))
                elif r < 0.56:
                    arcs.append((j, i))
        out_m = [0] * n; in_m = [0] * n
        for u, v in arcs:
            out_m[u] |= (1 << v); in_m[v] |= (1 << u)
        if any(in_m[x] == 0 for x in range(n)):
            continue
        qks = get_qks(n, out_m, in_m)
        covs = [qk_cov1(q, out_m) for q in qks]
        fam = [[c for c in covs if (c >> x) & 1] for x in range(n)]
        val, _, _ = solve_fh_exact(n, fam)
        if val == 1:
            analyze_dual(f"Tight 4-Col n=8 #{found+1}", n, arcs)
            found += 1
            if found >= 3:
                break
