#!/usr/bin/env python3
from fractions import Fraction
import random, sys
sys.path.insert(0, "scratch/sqk-lane-cl-lift-wlqk")
from cl_lift_exact import (
    enumerate_qks, induced_subgraph, closed_out_mask, exact_simplex_min
)

def exact_wlqk_val(k, cov_masks):
    """Exact max t s.t. A mu >= t, sum mu = 1, mu >= 0."""
    mq = len(cov_masks)
    if mq == 0:
        return Fraction(0)
    if k == 0:
        return Fraction(1)
    # Check if every vertex is covered by at least one QK
    union_cov = 0
    for cm in cov_masks:
        union_cov |= cm
    if union_cov != (1 << k) - 1:
        return Fraction(0)
    # Variables: mu_0..mu_{mq-1}, t
    # Minimize -t s.t. A mu - t >= 0, sum mu = 1
    A_ge = []
    b_ge = []
    for i in range(k):
        row = [Fraction(1) if ((cov_masks[q] >> i) & 1) else Fraction(0) for q in range(mq)] + [Fraction(-1)]
        A_ge.append(row)
        b_ge.append(Fraction(0))
    A_eq = [[Fraction(1)] * mq + [Fraction(0)]]
    b_eq = [Fraction(1)]
    c = [Fraction(0)] * mq + [Fraction(-1)]
    val, _ = exact_simplex_min(c, A_ge, b_ge, A_eq, b_eq)
    return -val if val is not None else None

def bad_wlqk_exact(n, adj, w):
    full = (1 << n) - 1
    in_mask = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_mask[v] |= (1 << u)
    vals = []
    for x in range(n):
        hx = full & ~(adj[x] | (1 << x))
        k, sa, ov = induced_subgraph(n, adj, hx)
        if k == 0:
            vals.append(Fraction(0))
            continue
        qs = enumerate_qks(k, sa)
        bad_sc = []
        for sq in qs:
            oq = 0
            for i in range(k):
                if (sq >> i) & 1:
                    oq |= (1 << ov[i])
            hit = (oq & in_mask[x]) != 0
            lifted = oq if hit else (oq | (1 << x))
            lcov = closed_out_mask(adj, lifted)
            lv = sum(w[v] for v in range(n) if (lcov >> v) & 1)
            if lv < Fraction(1, 2):
                bad_sc.append(closed_out_mask(sa, sq))
        vals.append(exact_wlqk_val(k, bad_sc))
    return min(vals), vals

# Unit test on C3: cov_masks = [3, 6, 5] => val = 2/3
print("Unit test C3:", exact_wlqk_val(3, [3, 6, 5]))

# Test on T9
adj9 = [212,157,168,401,324,91,398,304,39]
w9 = [Fraction(v, 50) for v in [0, 6, 0, 2, 0, 7, 8, 15, 12]]
mv, vs = bad_wlqk_exact(9, adj9, w9)
print("T9 bad_wlqk:", mv, [str(v) for v in vs])

# Test 50 random tournaments n=7,9
rng = random.Random(42)
max_mv = Fraction(0)
for n in [7, 9]:
    for _ in range(30):
        adj = [0] * n
        for u in range(n):
            for v in range(u+1, n):
                if rng.random() < 0.5: adj[u] |= (1 << v)
                else: adj[v] |= (1 << u)
        ws = [rng.randint(1, 20) for _ in range(n)]
        s = sum(ws)
        w = [Fraction(x, s) for x in ws]
        mv, _ = bad_wlqk_exact(n, adj, w)
        if mv > max_mv:
            max_mv = mv
print("Random tournaments n=7,9 max(min_x bad_wlqk):", max_mv)
