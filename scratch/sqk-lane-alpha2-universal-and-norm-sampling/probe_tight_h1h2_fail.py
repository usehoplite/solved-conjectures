import random
from fractions import Fraction
from probe_universal_a2_and_a3 import get_B, get_non_adj, all_qks_alpha2, gen_alpha2

random.seed(2026)

# Specifically test: put ALL weight on vertices v where H2 fails (M_QK(v) == empty and v in T),
# OR on pairs (u, v) where H1 fails (u in M(v) and B(u) & B(v) != 0)!
h2_support_cases = 0
h1_support_cases = 0
min_gap_h2 = Fraction(10, 1)
min_gap_h1 = Fraction(10, 1)
tight_h2 = None
tight_h1 = None

for n in [5, 6, 7, 8, 9, 10]:
    for _ in range(1500):
        adj = gen_alpha2(n, random.uniform(0.05, 0.45), random.uniform(0.0, 0.1))
        B = get_B(n, adj)
        M, in_adj = get_non_adj(n, adj)
        qks = all_qks_alpha2(n, adj, B, M)
        covs = []
        for q in qks:
            cm = 0
            for u in q: cm |= (1 << u) | adj[u]
            covs.append(cm)
        # Find H2-fail vertices
        h2_mask = 0
        for u in range(n):
            if B[u] != 0:
                ok = False
                m = M[u]
                while m:
                    v = (m & -m).bit_length() - 1
                    if (B[u] & B[v]) == 0:
                        ok = True; break
                    m &= m - 1
                if not ok:
                    h2_mask |= (1 << u)
        if h2_mask.bit_count() >= 2:
            h2_support_cases += 1
            W = h2_mask.bit_count()
            best = max((cm & h2_mask).bit_count() for cm in covs)
            gap = Fraction(best, W) - Fraction(W + 1, 2 * W)
            if gap < min_gap_h2:
                min_gap_h2 = gap
                tight_h2 = (n, adj, h2_mask, best, W, qks, B, M)
        # Find H1-fail vertices (involved in a bad non-edge)
        h1_mask = 0
        for u in range(n):
            m = M[u]
            while m:
                v = (m & -m).bit_length() - 1
                if (B[u] & B[v]) != 0:
                    h1_mask |= (1 << u) | (1 << v)
                m &= m - 1
        if h1_mask.bit_count() >= 3:
            h1_support_cases += 1
            W = h1_mask.bit_count()
            best = max((cm & h1_mask).bit_count() for cm in covs)
            gap = Fraction(best, W) - Fraction(W + 1, 2 * W)
            if gap < min_gap_h1:
                min_gap_h1 = gap
                tight_h1 = (n, adj, h1_mask, best, W, qks, B, M)

print(f"H2-support cases={h2_support_cases}, min_gap_h2={min_gap_h2}")
print(f"H1-support cases={h1_support_cases}, min_gap_h1={min_gap_h1}")
if tight_h2:
    n, adj, mask, best, W, qks, B, M = tight_h2
    print(f"Tightest H2-support: n={n}, W={W}, best={best}, lb={(W+1)/2}, mask={bin(mask)}")
if tight_h1:
    n, adj, mask, best, W, qks, B, M = tight_h1
    print(f"Tightest H1-support: n={n}, W={W}, best={best}, lb={(W+1)/2}, mask={bin(mask)}")
    for u in range(n):
        if (mask >> u) & 1:
            print(f"  *u={u}: adj={bin(adj[u])}, B={bin(B[u])}, M={bin(M[u])}")
        else:
            print(f"   u={u}: adj={bin(adj[u])}, B={bin(B[u])}, M={bin(M[u])}")
    print("  QKs:", qks)
