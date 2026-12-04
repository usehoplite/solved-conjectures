#!/usr/bin/env python3
from fractions import Fraction
from itertools import product

# Exact check of local discharging Psi(v) at a vertex v with k = d^-(v) in {1..4}
# and q incoming V1-leaves (d+(p_i)=1, d-(p_i)=1) + (k-q) in-neighbors with d+(p_i)>=2.
#
# For each p_i (i=0..k-1):
#   - d_i = 1 for i < q, and d_i in {2, 3, 4} for i >= q (note: d_i >= 2 can have d_i = 2, 3, or 4;
#     if p_i is in A(p_j) for m distinct N^-(p_j), d_i >= 1 + ...; let's model d_i in {2, 3, 4}!).
#   - A(p_i) = R_int[i] (subset of {0..k-1}\{i}) U R_ext[i] (external vertices, size e_i >= 0),
#     with |R_int[i]| + e_i <= 4.
#   - Oriented constraints on R_int:
#     (C1) If d_j == 1 (i.e. j < q), then j NOT in R_int[i] for ALL i!
#     (C2) If j in R_int[i] (meaning p_j in A(p_i), i.e. p_i in S(p_j)), and d_j == 2:
#          then N^+(p_j)\{v} = {x_j} is a singleton, so N^-(p_i) = {x_j} (p_i in V_1) and A(p_i) = N^-(x_j).
#          Hence if j in R_int[i1] and j in R_int[i2] with d_j == 2, then A(p_i1) == A(p_i2)!
#          (In particular, R_int[i1] == R_int[i2] and e_{i1} == e_{i2}, and their external sets coincide!)
#     (C3) If d_j == 2 and j in R_int[i], can i in R_int[j]?
#          If i in R_int[j] with d_i == 2: N^-(p_i)={x_j}, N^-(p_j)={x_i}, x_j != x_i (oriented: p_j->x_j->p_i->x_i->p_j is a 4-cycle! Allowed!).
#          Wait: if j in R_int[i] and d_j == 2, then p_j -> x_j -> p_i.
#          Can k_idx != i, j have BOTH j in R_int[i] and i in R_int[k_idx] with d_i == 2? Yes, p_j->x_j->p_i->x_i->p_k.
#
# Objective (for a1(v) = 1):
#   Phi_loc(v) = sum_{i=0}^{k-1} (|R_int[i]| + e_i) / d_i - k - |union_{i} R_ext[i]|
#   To maximize Phi_loc(v), we minimize |union_i R_ext[i]| = max_i e_i (achieved when all R_ext[i] are nested!).
#   Wait: with (C2), if d_j == 2 and j in R_int[i1] and j in R_int[i2], then R_int[i1] == R_int[i2] and e_{i1} == e_{i2}.
#   With v1-leaf transfer (-q):
#   Psi(v) = Phi_loc(v) - q.
#   And if lh-arc penalty applies (-1 when q >= 1): Psi_lh(v) = Psi(v) - (1 if q >= 1 else 0).

def check_kq(k, q):
    # d_i = 1 for i < q; for i >= q, test d_i in {2, 3, 4} (wait: if d_i >= 3, could it allow non-identical R_int?
    # Yes! So test d_i in {2, 3} where 3 represents >= 3!)
    best_psi = Fraction(-999)
    best_cfg = None
    d_choices = [(1,)] * q + [(2, 3)] * (k - q)
    for d_tuple in product(*d_choices):
        # Valid masks for R_int[i]: bits in {q..k-1} \ {i} (by C1, bits < q are forbidden!)
        valid_masks = []
        for i in range(k):
            allowed = [j for j in range(q, k) if j != i]
            masks = []
            for m in range(1 << len(allowed)):
                bitmask = 0
                for idx, j in enumerate(allowed):
                    if (m >> idx) & 1:
                        bitmask |= (1 << j)
                masks.append(bitmask)
            valid_masks.append(masks)

        for r_masks in product(*valid_masks):
            # Enforce C2: for each j >= q with d_tuple[j] == 2, all i with (r_masks[i] >> j) & 1 must have equal r_masks[i]
            ok_c2 = True
            eq_groups = []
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
                        eq_groups.append(grp)
            if not ok_c2:
                continue

            # Now choose e_i in {0 .. 4 - popcount(r_masks[i])}
            # Notice: to maximize sum (popcount + e_i)/d_i - max(e_i), for a fixed M = max_i e_i in {0..4},
            # we should set e_i = min(M, 4 - popcount(r_masks[i]))!
            # Check C2 on e_i: since r_masks[i] are equal in each eq_group, min(M, 4 - popcount) are ALSO equal!
            pops = [bin(m).count("1") for m in r_masks]
            for M in range(5):
                es = [min(M, 4 - pops[i]) for i in range(k)]
                if max(es) != M:
                    continue
                phi = sum(Fraction(pops[i] + es[i], d_tuple[i]) for i in range(k)) - k - M
                psi = phi - q
                if psi > best_psi:
                    best_psi = psi
                    best_cfg = (d_tuple, [bin(m) for m in r_masks], pops, es, M, phi, psi)
    lh_pen = 1 if q >= 1 else 0
    print(f"k={k}, q={q}: max Psi={best_psi} (with -1 lh-arc: {best_psi - lh_pen}) | cfg={best_cfg}")

for k in range(1, 5):
    for q in range(0, k + 1):
        check_kq(k, q)
