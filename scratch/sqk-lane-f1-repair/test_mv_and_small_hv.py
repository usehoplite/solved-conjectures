from fractions import Fraction
import random
import sys
sys.path.insert(0, "scratch/sqk-lane-f1-repair")
from test_hv_barrier import exact_game_val, all_qks, cov_of, check_hv_barrier_vertex
from test_mv_adversarial import check_mv_barrier_all

rng = random.Random(4242)

print("=== 1. Searching for smallest weighted H_v barrier (n = 5..10) ===")
for n in range(5, 11):
    found = None
    strict_found = None
    trials = 600 if n <= 8 else 250
    for t in range(trials):
        om = [0] * n
        p = rng.uniform(0.25, 0.55)
        oriented = (t % 2 == 0)
        for u in range(n):
            for v in range(u + 1, n):
                if oriented:
                    x = rng.random()
                    if x < p * 0.5: om[u] |= 1 << v
                    elif x < p: om[v] |= 1 << u
                else:
                    if rng.random() < p: om[u] |= 1 << v
                    if rng.random() < p: om[v] |= 1 << u
        # Test LP-optimal weight f* for Q(D) and uniform weight
        full = (1 << n) - 1
        q_covs = [cov_of(om, q) for q in all_qks(n, om, full)]
        vq, f_opt = exact_game_val(list(range(n)), q_covs)
        for fname, f in [("f_opt", f_opt), ("unif", [Fraction(1)] * n)]:
            min_hv = Fraction(2)
            for v in range(n):
                # Skip if H_v is empty (universal source)
                hv = full & ~((1 << v) | om[v])
                if hv == 0:
                    min_hv = Fraction(0)
                    break
                val_v, _, _, _ = check_hv_barrier_vertex(n, om, f, v)
                if val_v < min_hv:
                    min_hv = val_v
                    if min_hv < Fraction(1, 2):
                        break
            if min_hv >= Fraction(1, 2):
                arcs = [(u, v) for u in range(n) for v in range(n) if (om[u] >> v) & 1]
                if found is None:
                    found = (fname, min_hv, vq, f, arcs)
                if min_hv > Fraction(1, 2) and strict_found is None:
                    strict_found = (fname, min_hv, vq, f, arcs)
    if found:
        print(f"  n={n}: FOUND weighted H_v barrier! ({found[0]}, min_v val={found[1]}, val(Q)={found[2]})")
        if strict_found:
            print(f"    STRICT > 1/2! val={strict_found[1]}, f={strict_found[3]}, arcs={strict_found[4]}")
    else:
        print(f"  n={n}: no weighted H_v barrier in {trials} random digraphs")

print("\n=== 2. Testing M(v) barrier on graphs with val(F1) < val(Q) and on C3-blocker graphs ===")
# Build 8-vertex C3-blocker + heavy out-neighbor y, and 9-vertex seed from earlier
# Also test random digraphs with 50 random weights each on n=8, 9
max_mv_seen = Fraction(0)
for n in [8, 9]:
    for t in range(100):
        om = [0] * n
        p = rng.uniform(0.25, 0.5)
        for u in range(n):
            for v in range(u + 1, n):
                x = rng.random()
                if x < p * 0.5: om[u] |= 1 << v
                elif x < p: om[v] |= 1 << u
        full = (1 << n) - 1
        # Check M(v) barrier on 10 random weights
        for _ in range(10):
            f = [rng.randint(0, 10) for _ in range(n)]
            if sum(f) == 0:
                continue
            mv_val, bv, per_v = check_mv_barrier_all(n, om, f)
            if mv_val > max_mv_seen:
                max_mv_seen = mv_val
                arcs = [(u, v) for u in range(n) for v in range(n) if (om[u] >> v) & 1]
                print(f"  New max M(v) barrier: n={n}, min_v val={mv_val}, best_v={bv}, f={f}, per_v={per_v}")
print(f"Overall max min_v val_M(v)(B_v) seen = {max_mv_seen}")
