from fractions import Fraction
from itertools import product
from probe_51_33 import get_Htilde_covs, fast_check_half, solve_wlqk_with_u_in_U

def analyze_33_C3():
    B = [1, 2, 3]
    M = [4, 5, 6]
    n_H = 7
    orbits = []
    seen = set()
    for bm in product([0, 1, 2], repeat=9):
        b1 = (bm[1], bm[2], bm[0], bm[4], bm[5], bm[3], bm[7], bm[8], bm[6])
        b2 = (bm[2], bm[0], bm[1], bm[5], bm[3], bm[4], bm[8], bm[6], bm[7])
        canon = min(bm, b1, b2)
        if canon not in seen:
            seen.add(canon)
            orbits.append(canon)

    fails_a0 = 0
    fails_apos = 0
    fails_a0_tpos = 0
    fails_apos_samples = []
    fails_a0_all_bm = []
    for bm in orbits:
        adj_H = [0] * n_H
        adj_H[1] |= (1 << 2); adj_H[2] |= (1 << 3); adj_H[3] |= (1 << 1)
        adj_H[4] |= 1 | (1 << 5)
        adj_H[5] |= 1 | (1 << 6)
        adj_H[6] |= 1 | (1 << 4)
        for mi in range(3):
            mv = 4 + mi
            for bi in range(3):
                bv = 1 + bi
                r = bm[mi * 3 + bi]
                if r == 0: adj_H[bv] |= (1 << mv)
                elif r == 1: adj_H[mv] |= (1 << bv)
        indeg = [sum(1 for u in range(1, n_H) if (adj_H[u] >> mv) & 1) for mv in M]
        if any(d + 1 < 2 for d in indeg):
            continue
        valid_a = []
        for a_bits in range(8):
            if any(indeg[mi] + ((a_bits >> mi) & 1) < 2 for mi in range(3)):
                continue
            a_to_M = sum((1 << (4 + mi)) for mi in range(3) if (a_bits >> mi) & 1)
            sc_ok = True
            for smask in range(1, 8):
                S_bits = smask << 4
                if a_to_M & S_bits: continue
                if not any(adj_H[u] & S_bits for u in range(1, n_H) if not ((S_bits >> u) & 1)):
                    sc_ok = False; break
            if sc_ok:
                valid_a.append(a_bits)
        min_a = [a for a in valid_a if not any((b != a and (b & a) == b) for b in valid_a)]
        for a_bits in min_a:
            a_to_M = sum((1 << (4 + mi)) for mi in range(3) if (a_bits >> mi) & 1)
            covs = get_Htilde_covs(3, 3, adj_H, a_to_M)
            ok, _ = fast_check_half(8, covs)
            if not ok:
                tU = solve_wlqk_with_u_in_U(7, B, M, covs)
                if tU < Fraction(1, 2):
                    if a_bits == 0:
                        fails_a0 += 1
                        if tU > 0: fails_a0_tpos += 1
                        fails_a0_all_bm.append(bm)
                    else:
                        fails_apos += 1
                        if len(fails_apos_samples) < 5:
                            fails_apos_samples.append((a_bits, bm, tU))
    print(f"M=C3 fails with u* in U: a_bits==0: {fails_a0} (of which tU>0: {fails_a0_tpos}), a_bits!=0: {fails_apos}")
    if fails_apos_samples:
        print("  a_bits!=0 samples:", fails_apos_samples)
    # Check if EVERY a_bits==0 fail has EXACTLY ONE b -> m_i per m_i (matching)!
    matching_count = 0
    for bm in fails_a0_all_bm:
        # count zeros in each m_i row
        c0 = [sum(1 for bi in range(3) if bm[mi*3 + bi] == 0) for mi in range(3)]
        # count zeros in each b_j col
        cb = [sum(1 for mi in range(3) if bm[mi*3 + bi] == 0) for bi in range(3)]
        if c0 == [1, 1, 1] and cb == [1, 1, 1]:
            matching_count += 1
    print(f"  Of {fails_a0} a_bits==0 fails, exact 1-to-1 matching B->M count: {matching_count}")
    # Print the distinct B->M patterns among fails_a0
    pats = set()
    for bm in fails_a0_all_bm:
        pat = tuple(1 if x == 0 else 0 for x in bm)
        pats.add(pat)
    print(f"  Distinct B->M arc patterns in fails_a0 ({len(pats)}): {sorted(pats)}")

analyze_33_C3()
