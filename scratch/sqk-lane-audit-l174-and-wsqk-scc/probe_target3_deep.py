from fractions import Fraction
import random
from probe_target3_lp import is_alpha_le_2, is_sc, exact_his_wlqk_lp

# Test 1: Co-bipartite digraphs (two tournaments A, B with sparse arcs between them)
rng = random.Random(999)
for na, nb in [(3,3), (3,4), (4,4), (4,5)]:
    n = na + nb
    worst = Fraction(1)
    worst_info = None
    tested = 0
    for _ in range(800):
        if tested >= 150: break
        out = [0]*n
        # Tournament on A = 0..na-1
        for i in range(na):
            for j in range(i+1, na):
                if rng.random() < 0.5: out[i] |= (1 << j)
                else: out[j] |= (1 << i)
        # Tournament on B = na..n-1
        for i in range(na, n):
            for j in range(i+1, n):
                if rng.random() < 0.5: out[i] |= (1 << j)
                else: out[j] |= (1 << i)
        # Sparse arcs between A and B
        p = rng.choice([0.15, 0.25, 0.35])
        for i in range(na):
            for j in range(na, n):
                r = rng.random()
                if r < p/2: out[i] |= (1 << j)
                elif r < p: out[j] |= (1 << i)
        if not is_sc(n, out): continue
        tested += 1
        theta, w = exact_his_wlqk_lp(n, out)
        if theta is not None and w is not None and theta < worst:
            worst = theta
            worst_info = (out[:], w)
    print(f"Co-bipartite ({na},{nb}): tested {tested}, min exact theta* = {worst} ({float(worst):.6f})")
    if worst_info and worst < Fraction(3, 5):
        out_b, w_b = worst_info
        arcs = [(u, v) for u in range(n) for v in range(n) if (out_b[u] >> v) & 1]
        print(f"  arcs: {arcs}")
        print(f"  w: {[str(x) for x in w_b]}")
