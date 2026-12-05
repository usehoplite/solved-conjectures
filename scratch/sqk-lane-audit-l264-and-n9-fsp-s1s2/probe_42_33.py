import random
from fractions import Fraction
from itertools import product
from probe_Htilde import get_Htilde_qks, is_Htilde_valid_sc
from probe_targets import solve_wlqk_lp
from probe_exact_32_42_33 import solve_wlqk_with_u_in_U

def fast_check_half(n_tot, qks):
    """Fast O(m^2) sufficient check for t_WLQK >= 1/2:
    Check if ANY single QK covers all, or ANY pair (c1, c2) has c1 | c2 == full,
    or ANY triple (c1, c2, c3) has every vertex in at least 2 of them,
    or (1/4, 1/4, 1/2) covering! Only fall back to exact Fraction Simplex if needed.
    """
    full = (1 << n_tot) - 1
    covs = sorted(set(c for _, c in qks))
    # Quick union check
    u = 0
    for c in covs:
        u |= c
    if u != full:
        return False, Fraction(0)
    m = len(covs)
    for i in range(m):
        if covs[i] == full:
            return True, Fraction(1)
    # Check Strong-P (2-QK cover)
    for i in range(m):
        ci = covs[i]
        for j in range(i + 1, m):
            if (ci | covs[j]) == full:
                return True, Fraction(1, 2)
    # Check 3-QK (1/3, 1/3, 1/3) >= 2/3 or (1/4, 1/4, 1/2) >= 1/2
    for i in range(m):
        ci = covs[i]
        miss_i = full ^ ci
        for j in range(m):
            if j == i: continue
            cj = covs[j]
            # For 1/2*ci + 1/4*cj + 1/4*ck >= 1/2:
            # vertices in miss_i MUST be in BOTH cj and ck!
            if (cj & miss_i) != miss_i:
                continue
            # vertices in ci \ cj need nothing (already 1/2 from ci!)
            # Wait: that means ANY k with (ck & miss_i) == miss_i works!
            # So if ci | cj == full, already caught above; if miss_i subset cj, then 1/2 ci + 1/2 cj ALREADY >= 1/2!
            return True, Fraction(1, 2)
    # Fallback: exact Fraction Simplex!
    t_opt, _ = solve_wlqk_lp(n_tot, qks)
    return (t_opt >= Fraction(1, 2)), t_opt

def exhaustive_4_2():
    """Exhaustively verify ALL (|B|=4, |M-|=2) with no-source B in {C3->s, T4} and delta^-(M-) >= 2!"""
    # Two no-source 4-tournaments on B = {1, 2, 3, 4}:
    # 1. C3 -> s: 1->2->3->1, and 1,2,3 -> 4
    # 2. T4: 1->2,3; 2->3,4; 3->4; 4->1
    tournaments = [
        ("C3->s", [(1,2),(2,3),(3,1),(1,4),(2,4),(3,4)]),
        ("T4",    [(1,2),(1,3),(2,3),(2,4),(3,4),(4,1)]),
    ]
    n_B, n_M = 4, 2
    n_H = 7
    B = [1, 2, 3, 4]
    M = [5, 6]
    for tname, arcs in tournaments:
        total = 0
        fails = 0
        simplex_calls = 0
        strong_p = 0
        worst = None
        # Symmetry: for C3->s, 1,2,3 are cyclically symmetric, so we can fix or just run all (only 6561 * 2 = 13122!)
        for rel_56 in [0, 1]:  # 0: 5->6, 1: 5~6
            for bm_rels in product([0, 1, 2], repeat=8):
                if rel_56 == 1:
                    # triangle-free: no b with b~5 and b~6
                    if any(bm_rels[i] == 2 and bm_rels[4 + i] == 2 for i in range(4)):
                        continue
                adj_H = [0] * n_H
                for u, v in arcs:
                    adj_H[u] |= (1 << v)
                adj_H[5] |= 1
                adj_H[6] |= 1
                if rel_56 == 0:
                    adj_H[5] |= (1 << 6)
                for idx, b in enumerate(B):
                    r5 = bm_rels[idx]
                    if r5 == 0: adj_H[b] |= (1 << 5)
                    elif r5 == 1: adj_H[5] |= (1 << b)
                    r6 = bm_rels[4 + idx]
                    if r6 == 0: adj_H[b] |= (1 << 6)
                    elif r6 == 1: adj_H[6] |= (1 << b)
                # Quick lower bound on indeg(5) and indeg(6) with max a_to_M:
                in5_base = sum(1 for u in range(1, n_H) if (adj_H[u] >> 5) & 1)
                in6_base = sum(1 for u in range(1, n_H) if (adj_H[u] >> 6) & 1)
                if in5_base + 1 < 2 or in6_base + 1 < 2:
                    continue
                for a_bits in range(4):
                    a_to_M = 0
                    if a_bits & 1: a_to_M |= (1 << 5)
                    if a_bits & 2: a_to_M |= (1 << 6)
                    if in5_base + (a_bits & 1) < 2 or in6_base + ((a_bits >> 1) & 1) < 2:
                        continue
                    if not is_Htilde_valid_sc(4, 2, adj_H, a_to_M, min_indeg=2):
                        continue
                    total += 1
                    qks = get_Htilde_qks(4, 2, adj_H, a_to_M)
                    ok, t_val = fast_check_half(8, qks)
                    if ok:
                        strong_p += 1
                    else:
                        fails += 1
                        if worst is None or t_val < worst[0]:
                            worst = (t_val, rel_56, bm_rels, a_bits, adj_H)
        print(f"EXHAUSTIVE (4, 2) B={tname} [d->=2]: total={total}, pass={strong_p}, fails={fails}")
        if worst is not None:
            print(f"  WORST: t={worst[0]}, rel_56={worst[1]}, a_bits={worst[3]}, adj_H={worst[4]}")

exhaustive_4_2()
