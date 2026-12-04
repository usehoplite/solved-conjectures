import random
from fractions import Fraction
from probe_universal_a2_and_a3 import get_B, get_non_adj, all_qks_alpha2, gen_alpha2

random.seed(999)
strict_fails = 0
half_fails = 0
worst_gap = Fraction(1, 1)
worst_case = None

for n in [5, 6, 7, 8, 9, 10]:
    for rep in range(500):
        adj = gen_alpha2(n, random.uniform(0.05, 0.45), random.uniform(0.0, 0.15))
        B = get_B(n, adj)
        M, in_adj = get_non_adj(n, adj)
        qks = all_qks_alpha2(n, adj, B, M)
        covs = []
        for q in qks:
            cm = 0
            for u in q: cm |= (1 << u) | adj[u]
            covs.append(cm)
        # Test ALL 0-1 weight vectors for n<=8, or 60 random 0-1 subsets for n=9,10
        if n <= 7:
            masks = range(1, 1 << n)
        else:
            masks = [random.randint(1, (1 << n) - 1) for _ in range(80)]
        for mask in masks:
            W = mask.bit_count()
            # For 0-1 weights, sum(w_v^2) = W, so lb = W/2 + W/(2W) = (W + 1) / 2!
            best = max((cm & mask).bit_count() for cm in covs)
            # Check best >= (W + 1) / 2  <=>  2 * best >= W + 1
            if 2 * best < W + 1:
                strict_fails += 1
                gap = Fraction(best, W) - Fraction(W + 1, 2 * W)
                if gap < worst_gap:
                    worst_gap = gap
                    worst_case = (n, adj, mask, best, W, qks, B, M)
            if 2 * best < W:
                half_fails += 1

print(f"0-1 weight sweep: strict_fails={strict_fails}, half_fails={half_fails}, worst_gap={worst_gap}")
if worst_case:
    n, adj, mask, best, W, qks, B, M = worst_case
    print(f"STRICT FAIL WITNESS: n={n}, W={W}, best={best}, mask={bin(mask)}")
    for u in range(n):
        print(f"  u={u}: adj={bin(adj[u])}, B={bin(B[u])}, M={bin(M[u])}")
    print("  QKs:", qks)
