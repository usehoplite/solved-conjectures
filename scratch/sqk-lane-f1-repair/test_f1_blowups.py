from fractions import Fraction
import random
import sys
sys.path.insert(0, "scratch/sqk-lane-f1-repair")
from test_exact_lp import exact_game_val, all_qks, cov_of, f1_covs, fcl_covs

# 1. Find several small graphs with val(F1) < val(Q) on n=8, 9
rng = random.Random(123)
sep_graphs = []
for n in [8, 9]:
    for t in range(500 if n == 8 else 250):
        out_mask = [0] * n
        p = rng.uniform(0.25, 0.55)
        oriented = (t % 2 == 0)
        for u in range(n):
            for v in range(u + 1, n):
                if oriented:
                    x = rng.random()
                    if x < p * 0.5: out_mask[u] |= (1 << v)
                    elif x < p: out_mask[v] |= (1 << u)
                else:
                    if rng.random() < p: out_mask[u] |= (1 << v)
                    if rng.random() < p: out_mask[v] |= (1 << u)
        q_all = [cov_of(out_mask, q) for q in all_qks(n, out_mask)]
        c_f1 = f1_covs(n, out_mask)
        vq, _ = exact_game_val(n, q_all)
        vf1, f1_opt = exact_game_val(n, c_f1)
        if vf1 < vq:
            sep_graphs.append((n, vf1, vq, out_mask, f1_opt))
            print(f"Found sep: n={n}, oriented={oriented}, val(F1)={vf1} < val(Q)={vq}")
            if len(sep_graphs) >= 3:
                break
    if len(sep_graphs) >= 3:
        break

def lex_product(n1, out1, n2, out2):
    """D1[D2]: (u1, u2) -> (v1, v2) iff u1->v1 in D1, or (u1==v1 and u2->v2 in D2)."""
    n = n1 * n2
    out = [0] * n
    for u1 in range(n1):
        for u2 in range(n2):
            u = u1 * n2 + u2
            m = 0
            for v1 in range(n1):
                if (out1[u1] >> v1) & 1:
                    for v2 in range(n2):
                        m |= 1 << (v1 * n2 + v2)
            for v2 in range(n2):
                if (out2[u2] >> v2) & 1:
                    m |= 1 << (u1 * n2 + v2)
            out[u] = m
    return n, out

if sep_graphs:
    n0, vf1, vq, om0, f1_opt = sep_graphs[0]
    print(f"\n=== Testing blow-ups of n={n0} graph (val(F1)={vf1}, val(Q)={vq}) ===")
    # Blow up each vertex into I_2, K_2, or C_2 (2-cycle), or selective blow-up of high-weight vertices
    for name, n2, om2 in [("I_2", 2, [0, 0]), ("K_2(1->0)", 2, [0, 1]), ("C_2", 2, [2, 1])]:
        if n0 * n2 <= 16:
            nb, omb = lex_product(n0, om0, n2, om2)
            cf1 = f1_covs(nb, omb)
            # Only compute exact LP if small enough
            vf1_b, _ = exact_game_val(nb, cf1)
            print(f"  D[{name}] (n={nb}): |F1_covs|={len(cf1)}, val(F1)={vf1_b}")

# 2. Test sampled circulants for n = 15..18 (oriented and general)
print("\n=== Testing sampled circulants C_n(S) for n = 15..18 ===")
for n in [15, 16, 17, 18]:
    empty = 0
    low = 0
    min_v = Fraction(1)
    samples = 400 if n <= 16 else 200
    for t in range(samples):
        p = rng.uniform(0.15, 0.5)
        oriented = (t % 2 == 0)
        S = []
        if oriented:
            for d in range(1, (n + 1) // 2):
                if 2 * d == n:
                    continue
                x = rng.random()
                if x < p * 0.5: S.append(d)
                elif x < p: S.append(n - d)
        else:
            S = [d for d in range(1, n) if rng.random() < p]
        if not S:
            continue
        out_mask = [0] * n
        for u in range(n):
            m = 0
            for d in S:
                m |= 1 << ((u + d) % n)
            out_mask[u] = m
        # Check v = 0 by vertex-transitivity
        full = (1 << n) - 1
        in0 = sum((1 << u) for u in range(n) if (out_mask[u] & 1))
        m0 = full & ~(1 | out_mask[0] | in0)
        if m0.bit_count() > 14:
            continue
        r2 = [0] * n
        for u in range(n):
            m = out_mask[u]
            ru = (1 << u) | m
            while m:
                lsb = m & -m
                ru |= out_mask[lsb.bit_length() - 1]
                m ^= lsb
            r2[u] = ru
        best_c = 0
        for q in all_qks(n, out_mask, m0):
            reach = r2[0]
            m = q
            while m:
                lsb = m & -m
                reach |= r2[lsb.bit_length() - 1]
                m ^= lsb
            if reach == full:
                c = cov_of(out_mask, q | 1).bit_count()
                if c > best_c:
                    best_c = c
        if best_c == 0:
            empty += 1
            print(f"  [EMPTY F1!] C_{n}({S})")
        else:
            v = Fraction(best_c, n)
            if v < min_v: min_v = v
            if v < Fraction(1, 2):
                low += 1
                print(f"  [LOW VAL!] C_{n}({S}): {v}")
    print(f"  n={n}: samples={samples}, empty={empty}, low={low}, min_val={min_v}")
