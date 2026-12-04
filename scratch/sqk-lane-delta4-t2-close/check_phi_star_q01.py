#!/usr/bin/env python3
from fractions import Fraction
from itertools import product

# Exact check of Phi_loc^*(v) for v not in V_1 (k = d^-(v) in {2,3,4})
# with q in {0, 1} incoming V_1-leaves (d+(p_0)=1, p_0 in V_1) and (k-q) in-neighbors with d+(p_i) >= 2.
# Each p_i (i >= q) has a flag v1[i] in {0, 1} indicating whether p_i in V_1, and d_i in {2, 3} (3 = >=3).
# Exact oriented constraints:
#   (C1) If d_j == 1 (j < q), then j not in R_int[i] for all i.
#   (C2) If d_j == 2 and j in R_int[i], then v1[i] MUST be 1 (since N^-(p_i) <= N^+(p_j)\{v} has size 1)!
#        AND all i with j in R_int[i] share the SAME unique in-neighbor x_j, so A(p_i) are IDENTICAL
#        (same R_int[i] and same external set)!
#   (C3) If d_j == 2 and j in R_int[i] and d_i == 2 and i in R_int[k_idx], that's fine (4-cycle).
#        Wait: can j in R_int[i] AND i in R_int[j] with d_j == d_i == 2? Yes, p_j->x_j->p_i->x_i->p_j.
#        Can we have a 3-cycle of d+=2? p_0->x_0->p_1->x_1->p_2->x_2->p_0. Yes.
#   (C4) For each i, |R_int[i]| + e_i <= 4.
#   Phi_loc^*(v) = sum_i (|R_int[i]| + e_i - v1[i]) / d_i - k - |union_i R_ext[i]|.

def check_kq(k, q):
    best = Fraction(-999)
    best_cfgs = []
    d_choices = [(1,)] * q + [(2, 3)] * (k - q)
    v1_choices = [(1,)] * q + [(0, 1)] * (k - q)

    for d_tuple in product(*d_choices):
        for v1_tuple in product(*v1_choices):
            valid_masks = []
            for i in range(k):
                allowed = [j for j in range(q, k) if j != i and not (d_tuple[j] == 2 and v1_tuple[i] == 0)]
                masks = []
                for m in range(1 << len(allowed)):
                    bm = 0
                    for idx, j in enumerate(allowed):
                        if (m >> idx) & 1:
                            bm |= (1 << j)
                    masks.append(bm)
                valid_masks.append(masks)

            for r_masks in product(*valid_masks):
                # Enforce C2 equality groups for d_j == 2
                ok_c2 = True
                for j in range(q, k):
                    if d_tuple[j] == 2:
                        grp = [i for i in range(k) if (r_masks[i] >> j) & 1]
                        if len(grp) >= 2:
                            for i in grp[1:]:
                                if r_masks[i] != r_masks[grp[0]]:
                                    ok_c2 = False
                                    break
                            if not ok_c2:
                                break
                if not ok_c2:
                    continue
                pops = [bin(m).count("1") for m in r_masks]
                for M in range(5):
                    es = [min(M, 4 - pops[i]) for i in range(k)]
                    if max(es) != M:
                        continue
                    # Note: if i has |A(p_i)| == 0, wait: can |A(p_i)| == 0 and v1[i] == 1?
                    # Still (0 - 1)/d_i <= 0 is valid!
                    val = sum(Fraction(pops[i] + es[i] - v1_tuple[i], d_tuple[i]) for i in range(k)) - k - M
                    if val > best:
                        best = val
                        best_cfgs = [(d_tuple, v1_tuple, [bin(m) for m in r_masks], es, M)]
                    elif val == best and len(best_cfgs) < 5:
                        best_cfgs.append((d_tuple, v1_tuple, [bin(m) for m in r_masks], es, M))
    lh_pen = 1 if q >= 1 else 0
    print(f"k={k}, q={q}: max Phi*={best} (with -1 lh-arc: {best - lh_pen}) | #top={len(best_cfgs)} | sample={best_cfgs[0]}")

for k in range(2, 5):
    for q in [0, 1]:
        check_kq(k, q)
