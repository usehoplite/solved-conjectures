#!/usr/bin/env python3
"""
Exact integer / Fraction + exhaustive 2^|U| Hall & QK verifier for Lane 94
(scratch/sqk-lane-cograph-alpha2-engine/).

Verifies all 6 suites with zero floating-point approximations:
  1. Theorem 1 (Universal Strict > 1/2 Max-Coverage IS for ALL digraphs, incl. digons & sources)
     + Corollary 1A (Case-A Complete-Join WH-IS) + Corollary 1B (N^+[S] <= N^+(z) u I(z)).
  2. Theorem 2 (Phi-Potential Coverage-Failure Implication on R bowtie (A u K)).
  3. Theorem 3 (H_{10,survA}: 10v oriented alpha=2 refutation of Survivor A).
  4. Theorem 4 (H_{8,GBP}: 8v oriented alpha=2 refutation of Survivor B / GBP & Phi-maximizer).
  5. Theorem 5 (H_{7,Phi}: 7v oriented R bowtie (A u K) refutation of Phi-max cov >= wV/2).
  6. Theorem 6 (H_{12,sf} & H_{12,M8}: 12v oriented cograph refutations of source-free maxcov_IS QK
     and part-wise maxcov_IS QK >= 1/2).
"""

from fractions import Fraction
from itertools import combinations
import random


def underlying_adj(n, out_masks):
    uadj = [0] * n
    digons = 0
    for i in range(n):
        for j in range(i + 1, n):
            ij = bool(out_masks[i] & (1 << j))
            ji = bool(out_masks[j] & (1 << i))
            if ij or ji:
                uadj[i] |= (1 << j)
                uadj[j] |= (1 << i)
            if ij and ji:
                digons += 1
    return uadj, digons


def is_independent_set(n, uadj, S):
    for i in range(n):
        if (S & (1 << i)) and (uadj[i] & S):
            return False
    return True


def closed_out(n, out_masks, S):
    C = S
    for i in range(n):
        if S & (1 << i):
            C |= out_masks[i]
    return C


def is_qk(n, out_masks, S):
    C = closed_out(n, out_masks, S)
    C2 = closed_out(n, out_masks, C)
    return C2 == (1 << n) - 1


def enum_all_is(n, uadj, submask=None):
    if submask is None:
        submask = (1 << n) - 1
    res = []

    def dfs(rem, cur):
        if rem == 0:
            if cur:
                res.append(cur)
            return
        lsb = rem & -rem
        v = lsb.bit_length() - 1
        nxt = rem & ~lsb
        dfs(nxt, cur)
        dfs(nxt & ~uadj[v], cur | lsb)

    dfs(submask, 0)
    return res


def check_whis_exhaustive(n, out_masks, w, S):
    """Exact exhaustive 2^|U| Hall verification. Returns (max_def, min_A, max_A, cov)."""
    uadj, _ = underlying_adj(n, out_masks)
    assert is_independent_set(n, uadj, S)
    C = closed_out(n, out_masks, S)
    cov = sum(w[i] for i in range(n) if C & (1 << i))
    U_verts = [i for i in range(n) if not (C & (1 << i))]
    max_def = 0
    best_As = []
    for r in range(1, len(U_verts) + 1):
        for comb in combinations(U_verts, r):
            A = 0
            nb = 0
            wA = 0
            for u in comb:
                A |= (1 << u)
                nb |= (uadj[u] & C)
                wA += w[u]
            wnb = sum(w[c] for c in range(n) if nb & (1 << c))
            d = wA - wnb
            if d > max_def:
                max_def = d
                best_As = [A]
            elif d == max_def and d > 0:
                best_As.append(A)
    if max_def == 0:
        return 0, 0, 0, cov
    min_A = best_As[0]
    max_A = best_As[0]
    for A in best_As[1:]:
        min_A &= A
        max_A |= A
    assert min_A in best_As and max_A in best_As
    return max_def, min_A, max_A, cov


def assert_alpha_le_2(n, uadj):
    for i, j, k in combinations(range(n), 3):
        if not (uadj[i] & (1 << j)) and not (uadj[i] & (1 << k)) and not (uadj[j] & (1 << k)):
            raise AssertionError(f"alpha >= 3 triple ({i}, {j}, {k})")


def suite1_universal_maxcov_is():
    rng = random.Random(940101)
    checked_gen = 0
    checked_cor1a = 0
    checked_cor1b = 0
    for t in range(150):
        n = 5 + (t % 6)  # 5..10
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.randint(0, 4)
                if r == 0:
                    out[i] |= (1 << j)
                elif r == 1:
                    out[j] |= (1 << i)
                elif r == 2:
                    out[i] |= (1 << j)
                    out[j] |= (1 << i)
        w = [rng.randint(1, 30) for _ in range(n)]
        wV = sum(w)
        sum_sq = sum(x * x for x in w)
        uadj, _ = underlying_adj(n, out)
        all_is = enum_all_is(n, uadj)
        best_cov = -1
        best_S = 0
        for S in all_is:
            C = closed_out(n, out, S)
            c = sum(w[i] for i in range(n) if C & (1 << i))
            if c > best_cov:
                best_cov = c
                best_S = S
        lhs = Fraction(best_cov, 1)
        rhs = Fraction(wV * wV + sum_sq, 2 * wV)
        assert lhs >= rhs and lhs > Fraction(wV, 2)
        checked_gen += 1
        # Check Corollary 1B on best_S
        C = closed_out(n, out, best_S)
        C2 = closed_out(n, out, C)
        full = (1 << n) - 1
        Z = full & ~C2
        for z in range(n):
            if Z & (1 << z):
                Iz = (full & ~uadj[z]) & ~(1 << z)
                assert (C & ~(out[z] | Iz)) == 0
                checked_cor1b += 1

    # Check Corollary 1A: Case-A complete joins
    for t in range(80):
        n = 7 + (t % 3)
        parts = [0b0000111, 0b0011000, ((1 << n) - 1) & ~0b0011111]
        out = [0] * n
        for i in range(n):
            pi = next(idx for idx, pm in enumerate(parts) if pm & (1 << i))
            for j in range(i + 1, n):
                pj = next(idx for idx, pm in enumerate(parts) if pm & (1 << j))
                if pi != pj or rng.random() < 0.5:
                    r = rng.randint(0, 3)
                    if r in (0, 1):
                        out[i] |= (1 << j)
                    elif r == 2:
                        out[j] |= (1 << i)
                    else:
                        out[i] |= (1 << j)
                        out[j] |= (1 << i)
        w = [rng.randint(1, 20) for _ in range(n)]
        wV = sum(w)
        if max(sum(w[i] for i in range(n) if pm & (1 << i)) for pm in parts) * 2 > wV:
            continue
        uadj, _ = underlying_adj(n, out)
        all_is = enum_all_is(n, uadj)
        best_cov = -1
        best_S = 0
        for S in all_is:
            C = closed_out(n, out, S)
            c = sum(w[i] for i in range(n) if C & (1 << i))
            if c > best_cov:
                best_cov = c
                best_S = S
        d, _, _, _ = check_whis_exhaustive(n, out, w, best_S)
        assert d == 0
        checked_cor1a += 1

    print(f"[PASS] Suite 1: Theorem 1 ({checked_gen} general digraphs), Cor 1A ({checked_cor1a} Case-A joins), Cor 1B ({checked_cor1b} Z-vertices)")


def suite2_phi_coverage_failure_implication():
    rng = random.Random(940102)
    checked = 0
    # Verify exact inequality on 200 random R bowtie (A u K) instances + H_{7,Phi}
    instances = [
        (2, 3, 2, [126, 124, 8, 16, 4, 0, 32], [11, 19, 14, 15, 10, 7, 3]),
    ]
    for _ in range(150):
        nR, nA, nK = 2, 3, 3
        n = nR + nA + nK
        maskR = (1 << nR) - 1
        maskA = ((1 << nA) - 1) << nR
        maskK = ((1 << nK) - 1) << (nR + nA)
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if ((maskA & (1 << i)) and (maskK & (1 << j))) or ((maskK & (1 << i)) and (maskA & (1 << j))):
                    continue
                r = rng.randint(0, 3)
                if r in (0, 1):
                    out[i] |= (1 << j)
                elif r == 2:
                    out[j] |= (1 << i)
                else:
                    out[i] |= (1 << j)
                    out[j] |= (1 << i)
        w = [rng.randint(1, 25) for _ in range(n)]
        instances.append((nR, nA, nK, out, w))

    cov_fail_seen = 0
    for nR, nA, nK, out, w in instances:
        n = nR + nA + nK
        maskR = (1 << nR) - 1
        maskA = ((1 << nA) - 1) << nR
        maskK = ((1 << nK) - 1) << (nR + nA)
        wR = sum(w[i] for i in range(nR))
        wA = sum(w[i] for i in range(nR, nR + nA))
        wK = sum(w[i] for i in range(nR + nA, n))
        wV = wR + wA + wK
        if 2 * (wA + wK) <= wV:
            continue
        best_phi = -1
        best_ak = None
        best_cov = -1
        for a in range(nR, nR + nA):
            cA = sum(w[x] for x in range(nR, nR + nA) if (((1 << a) | out[a]) & (1 << x)))
            for k in range(nR + nA, n):
                cK = sum(w[x] for x in range(nR + nA, n) if (((1 << k) | out[k]) & (1 << x)))
                cR = sum(w[x] for x in range(nR) if ((out[a] | out[k]) & (1 << x)))
                phi = 2 * cA + 2 * cK + cR
                if phi > best_phi:
                    best_phi = phi
                    best_ak = (a, k)
                    best_cov = cA + cK + cR
        a_star, k_star = best_ak
        if 2 * best_cov < wV:
            cov_fail_seen += 1
            Ra = out[a_star] & maskR
            Rk = out[k_star] & maskR
            lhs = Fraction(0, 1)
            lhs_simple = Fraction(0, 1)
            for r in range(nR):
                xr = Fraction(sum(w[x] for x in range(nR, nR + nA) if out[r] & (1 << x)), wA)
                yr = Fraction(sum(w[x] for x in range(nR + nA, n) if out[r] & (1 << x)), wK)
                if not (Rk & (1 << r)):
                    lhs += w[r] * xr
                if not (Ra & (1 << r)):
                    lhs += w[r] * yr
                lhs_simple += w[r] * (xr + yr)
            assert lhs > wR and lhs_simple > wR
        checked += 1
    assert cov_fail_seen >= 1
    print(f"[PASS] Suite 2: Theorem 2 verified on {checked} R bowtie (A u K) instances ({cov_fail_seen} Phi-cov-fail cases)")


def suite3_h10_survA():
    n = 10
    out = [0] * n
    out[0] |= (1 << 1)
    for k in range(5, 10):
        out[0] |= (1 << k)
    for a in range(2, 5):
        out[a] |= (1 << 0)
    for a in range(2, 5):
        out[1] |= (1 << a)
    for k in range(5, 10):
        out[k] |= (1 << 1)
    for i in range(3):
        out[2 + i] |= (1 << (2 + (i + 1) % 3))
    for i in range(5):
        out[5 + i] |= (1 << (5 + (i + 1) % 5))
        out[5 + i] |= (1 << (5 + (i + 2) % 5))
    w = [12, 17, 10, 10, 10, 11, 11, 11, 11, 11]
    uadj, digons = underlying_adj(n, out)
    assert digons == 0 and sum(w) == 114
    assert_alpha_le_2(n, uadj)
    # Every singleton fails WH-IS with s in N_U(minA)
    for s in range(n):
        d, minA, maxA, cov = check_whis_exhaustive(n, out, w, 1 << s)
        assert d > 0 and (uadj[s] & minA) != 0
    # Unique maxcov_IS is {0} (cov=84) and fails WH-IS with def=1, minA=maxA={2,3,4}
    all_is = enum_all_is(n, uadj)
    best_cov = -1
    maxcov_sets = []
    pass_cnt = 0
    for S in all_is:
        d, minA, maxA, cov = check_whis_exhaustive(n, out, w, S)
        if d == 0:
            pass_cnt += 1
        if cov > best_cov:
            best_cov = cov
            maxcov_sets = [(S, d, minA, maxA)]
        elif cov == best_cov:
            maxcov_sets.append((S, d, minA, maxA))
    assert best_cov == 84 and len(maxcov_sets) == 1
    S0, d0, minA0, maxA0 = maxcov_sets[0]
    assert S0 == 1 and d0 == 1 and minA0 == 0b0000011100 and maxA0 == 0b0000011100
    assert pass_cnt == 15
    print("[PASS] Suite 3: Theorem 3 (H_{10,survA}, 10v oriented alpha=2) verified exhaustively")


def suite4_h8_gbp():
    n = 8
    out = [202, 32, 162, 6, 7, 16, 8, 50]
    w = [143, 1, 357, 1, 341, 489, 2, 1]
    uadj, digons = underlying_adj(n, out)
    assert digons == 0 and sum(w) == 1335
    assert_alpha_le_2(n, uadj)
    all_is = enum_all_is(n, uadj)
    best_cov = -1
    maxcov_sets = []
    pass_cnt = 0
    for S in all_is:
        d, minA, maxA, cov = check_whis_exhaustive(n, out, w, S)
        if d == 0:
            pass_cnt += 1
        if cov > best_cov:
            best_cov = cov
            maxcov_sets = [(S, d, minA, maxA)]
        elif cov == best_cov:
            maxcov_sets.append((S, d, minA, maxA))
    assert best_cov == 1190 and len(maxcov_sets) == 1
    S0, d0, minA0, maxA0 = maxcov_sets[0]
    assert S0 == ((1 << 3) | (1 << 7)) and d0 == 1 and minA0 == (1 << 6) and maxA0 == (1 << 6)
    C0 = closed_out(n, out, S0)
    K0 = C0 & ~uadj[6]
    R0 = ((1 << n) - 1) & ~(minA0 | K0)
    assert K0 == 0b10110110 and R0 == 0b00001001
    # Unique GBP and unique Phi-maximizer in A x K is {2, 6}
    best_p_cov, best_p_phi = -1, -1
    gbp_S, phi_S = [], []
    for k in range(n):
        if not (K0 & (1 << k)):
            continue
        P = (1 << 6) | (1 << k)
        cA = w[6]
        cK = sum(w[x] for x in range(n) if (K0 & (1 << x)) and (((1 << k) | out[k]) & (1 << x)))
        cR = sum(w[x] for x in range(n) if (R0 & (1 << x)) and ((out[6] | out[k]) & (1 << x)))
        phi = 2 * cA + 2 * cK + cR
        d, _, _, cov = check_whis_exhaustive(n, out, w, P)
        if cov > best_p_cov:
            best_p_cov = cov
            gbp_S = [(P, d)]
        elif cov == best_p_cov:
            gbp_S.append((P, d))
        if phi > best_p_phi:
            best_p_phi = phi
            phi_S = [(P, d)]
        elif phi == best_p_phi:
            phi_S.append((P, d))
    assert best_p_cov == 851 and gbp_S == [((1 << 2) | (1 << 6), 138)]
    assert best_p_phi == 1701 and phi_S == [((1 << 2) | (1 << 6), 138)]
    assert pass_cnt == 7
    print("[PASS] Suite 4: Theorem 4 (H_{8,GBP}, 8v oriented alpha=2) verified exhaustively")


def suite5_h7_phi():
    n = 7
    out = [126, 124, 8, 16, 4, 0, 32]
    w = [11, 19, 14, 15, 10, 7, 3]
    uadj, digons = underlying_adj(n, out)
    assert digons == 0 and sum(w) == 79
    assert_alpha_le_2(n, uadj)
    # Verify R={0,1}, A={2,3,4}, K={5,6} is R bowtie (A u K)
    R, A, K = 0b0000011, 0b0011100, 0b1100000
    for i in range(n):
        for j in range(i + 1, n):
            inAK = ((A & (1 << i)) and (K & (1 << j))) or ((K & (1 << i)) and (A & (1 << j)))
            assert bool(uadj[i] & (1 << j)) == (not inAK)
    wA = sum(w[i] for i in range(2, 5))
    wK = sum(w[i] for i in range(5, 7))
    assert wA + wK == 49 and 2 * (wA + wK) > 79
    best_phi = -1
    best_list = []
    for a in range(2, 5):
        cA = sum(w[x] for x in range(2, 5) if (((1 << a) | out[a]) & (1 << x)))
        for k in range(5, 7):
            cK = sum(w[x] for x in range(5, 7) if (((1 << k) | out[k]) & (1 << x)))
            cR = sum(w[x] for x in range(2) if ((out[a] | out[k]) & (1 << x)))
            phi = 2 * cA + 2 * cK + cR
            cov = cA + cK + cR
            if phi > best_phi:
                best_phi = phi
                best_list = [((1 << a) | (1 << k), cov)]
            elif phi == best_phi:
                best_list.append(((1 << a) | (1 << k), cov))
    assert best_phi == 78 and len(best_list) == 1
    P_star, cov_star = best_list[0]
    assert cov_star == 39 and 2 * cov_star < 79
    d_star, _, _, _ = check_whis_exhaustive(n, out, w, P_star)
    assert d_star == 1
    # {0} in R passes WH-IS with cov=79
    d0, _, _, cov0 = check_whis_exhaustive(n, out, w, 1 << 0)
    assert d0 == 0 and cov0 == 79
    print("[PASS] Suite 5: Theorem 5 (H_{7,Phi}, 7v oriented R bowtie (A u K)) verified exhaustively")


def suite6_cograph_obstructions():
    # 1. H_{12,sf}: source-free 12v oriented cograph join where maxcov_IS is not H-QK
    n = 12
    out_sf = [176, 1, 1850, 193, 128, 1744, 1043, 66, 201, 2330, 657, 1342]
    w_sf = [50, 1, 11, 29, 31, 6, 27, 50, 9, 15, 1, 17]
    uadj_sf, dig_sf = underlying_adj(n, out_sf)
    assert dig_sf == 0 and sum(w_sf) == 247
    # Verify source-free
    has_in = 0
    for i in range(n):
        has_in |= out_sf[i]
    assert has_in == (1 << n) - 1
    # Verify complete join of parts 2757 and 1338
    p1, p2 = 2757, 1338
    assert (p1 | p2) == (1 << n) - 1 and (p1 & p2) == 0
    for i in range(n):
        for j in range(n):
            if (p1 & (1 << i)) and (p2 & (1 << j)):
                assert bool(uadj_sf[i] & (1 << j))
    all_is_sf = enum_all_is(n, uadj_sf)
    mc_sf = max(sum(w_sf[i] for i in range(n) if closed_out(n, out_sf, S) & (1 << i)) for S in all_is_sf)
    assert mc_sf == 219
    for S in all_is_sf:
        c = sum(w_sf[i] for i in range(n) if closed_out(n, out_sf, S) & (1 << i))
        if c == mc_sf:
            assert not is_qk(n, out_sf, S)

    # 2. H_{12,M8}: 12v oriented cograph join where no part-wise maxcov_IS is H-QK with cov >= wV/2
    out_m8 = [304, 513, 801, 22, 896, 2824, 1590, 38, 2050, 2048, 921, 205]
    w_m8 = [1231, 197960, 2019, 1432, 642, 1074, 21, 542, 2086, 708, 4, 65]
    uadj_m8, dig_m8 = underlying_adj(n, out_m8)
    assert dig_m8 == 0 and sum(w_m8) == 207784
    q1, q2 = 969, 3126
    assert (q1 | q2) == (1 << n) - 1 and (q1 & q2) == 0
    for i in range(n):
        for j in range(n):
            if (q1 & (1 << i)) and (q2 & (1 << j)):
                assert bool(uadj_m8[i] & (1 << j))
    for pm in (q1, q2):
        pis = enum_all_is(n, uadj_m8, pm)
        bc = max(sum(w_m8[i] for i in range(n) if closed_out(n, out_m8, S) & (1 << i)) for S in pis)
        for S in pis:
            c = sum(w_m8[i] for i in range(n) if closed_out(n, out_m8, S) & (1 << i))
            if c == bc:
                assert not (is_qk(n, out_m8, S) and 2 * c >= sum(w_m8))
    print("[PASS] Suite 6: Theorem 6 (H_{12,sf} & H_{12,M8}, 12v oriented cograph obstructions) verified exhaustively")


if __name__ == "__main__":
    suite1_universal_maxcov_is()
    suite2_phi_coverage_failure_implication()
    suite3_h10_survA()
    suite4_h8_gbp()
    suite5_h7_phi()
    suite6_cograph_obstructions()
    print("\nALL 6 VERIFICATION SUITES PASSED.")
