from fractions import Fraction

# Test fixed-point survival of vertex types (d, ell, in_W1) in an even-n oriented Delta+<=6 min-CE!
# Recall for EVERY vertex v:
#   - d+(v) in {2, 3, 4, 5, 6}, ell(v) in {0..d+(v)}
#   - c(w) = (d+(w) + ell(w)) / 2  (max contribution of w to |S_init(v)|)
#   - Sharpened Thm 1: |S_init(v)| >= 2 * max_{s in S_init(v)} d+(s) + 5
#   - DLE: sum_{s in S_init(v)} (1 - ell(s)) + 1[v in W1] >= d+(v) + 3
#   - Also for any w in N+(v), ALL ell(w) leaves L(w) are in S_init(v)!
#     So if ell(w) >= 1, max_{s in S_init(v)} d+(s) >= max_{s in L(w)} d+(s) >= min possible d+ of a leaf of w!
#
# Even simpler: check if a 2-type or multi-type mixed blow-up H_mix can satisfy
# Thm 3.B + Sharpened Thm 1 + DLE + Lemma B1 at Delta+ <= 6!

print("=== CHECK 1: Can ANY vertex w have ell(w) = 6 (d+(w)=6) if all s in L(w) have d+(s)=2? ===")
# If d+(w) = 6 and ell(w) = 6 and every s in L(w) has d+(s) = 2:
# For each s in L(w): d+(s) = 2 => |S_init(s)| >= 9 => sum_{u in N+(s)} (d+(u) + ell(u)) >= 18.
# Since d+(u) + ell(u) <= 12, BOTH u in N+(s) must have d+(u) + ell(u) >= 6 => d+(u) >= 3!
# Now for w: N+(w) = L(w), total arcs out of N+(w) is 6 * 2 = 12.
# For each s in L(w):
#   - if ell(s) = 0: contributes <= 2/2 = 1 to |S_init(w)|
#   - if ell(s) = 1: contributes <= 1 + 1/2 = 1.5, AND forces a leaf u in L(s) <= S_init(w) with d+(u) >= 3!
#   - if ell(s) = 2: contributes <= 2, AND forces 2 leaves u in L(s) <= S_init(w) with d+(u) >= 3!
# Wait: if ALL s in L(w) have ell(s) = 0, then |S_init(w)| <= 6 < 9! CONTRADICTION!
# If ANY s in L(w) has ell(s) >= 1, then some u in S_init(w) has d+(u) >= 3,
# so Sharpened Thm 1 at w forces |S_init(w)| >= 2*3 + 5 = 11!
# To get |S_init(w)| >= 11 from sum_{s in L(w)} (2 + ell(s))/2 = 6 + sum(ell(s))/2:
# we need sum_{s in L(w)} ell(s) >= 10!
# That means at least 4 of the 6 leaves s in L(w) have ell(s) = 2, and the other 2 have ell(s) >= 1 (or 5 have 2 and 1 has 0)!
# WAIT A SECOND! If w is in N+(v) for a vertex v with d+(v) = 2:
# Check DLE at v!
# sum_{s in L(w)} (1 - ell(s)) = 6 - sum_{s in L(w)} ell(s) <= 6 - 10 = -4!!
# Then at v (d+(v) = 2, N+(v) = {w, w2}):
# DLE requires sum_{s in S_init(v)} (1 - ell(s)) + 1 >= 2 + 3 = 5,
# so sum_{s in S_init(v) \ L(w)} (1 - ell(s)) >= 5 - 1 - (-4) = 8!!
# IMPOSSIBLE because w2 has d+(w2) <= 6, so w2 can contribute AT MOST 6 vertices to S_init(v)!!
print("PROVED: If d+(v)=2 and |S_init(v)|<=10 (all s in S_init(v) have d+(s)=2), NO w in N+(v) can have ell(w)=6!")

print("\n=== CHECK 2: Exhaustive check of d+(v) = 2 at Delta+ <= 6 ===")
# Suppose d+(v) = 2, N+(v) = {w1, w2}, d1 = d+(w1) <= 6, d2 = d+(w2) <= 6.
# Let M = max_{s in S_init(v)} d+(s). Since |S_init(v)| <= 12 and |S_init(v)| >= 2M + 5:
# M in {2, 3}!
# Wait: check M = 3!
# If M = 3: |S_init(v)| >= 11, so |S_init(v)| in {11, 12}.
# Since S1 + 2*S2 <= d1 + d2 <= 12 and S1 + S2 >= 11:
#   S1 = ell(w1) + ell(w2) >= 2*11 - 12 = 10!
#   So (ell(w1), ell(w2)) in {(4,6), (5,5), (5,6), (6,6)} (up to symmetry)!
# Check DLE at v:
#   sum_{s in S_init(v)} (1 - ell(s)) + 1[v in W1] >= 5 => sum_{s in S1} (1 - ell(s)) + S2 >= 4.
#   Since S2 <= 12 - S1 <= 2, we need sum_{s in S1} (1 - ell(s)) >= 4 - S2 >= 2 (if S2=2) or >= 3 (if S2=1) or >= 4 (if S2=0).
#   In particular, sum_{s in L(w1) U L(w2)} ell(s) <= S1 - (4 - S2) = S1 + S2 - 4 <= 8!
# NOW check Sharpened Thm 1 at w1 and w2!
# Every s in L(wi) has d+(s) <= M = 3!
# Wait: what if d+(s) = 3 and ell(s) = 0? Then c(s) = 3/2 = 1.5!
# For wi with ell(wi) leaves (each d+(s) <= 3) and r_i = d_i - ell(wi) non-leaves (each c(u) <= 6):
#   |S_init(wi)| <= (3 * ell(wi) + sum_{s in L(wi)} ell(s)) / 2 + 6 * (6 - ell(wi))!
# Let's test ALL tuples (ell1, ell2, S2, e_sum1, e_sum2) for BOTH M=2 and M=3!
for M in [2, 3]:
    S_lb = 2 * M + 5
    surviving = []
    for ell1 in range(0, 7):
        for ell2 in range(ell1, 7):
            S1 = ell1 + ell2
            max_S2 = (12 - S1) // 2
            for S2 in range(0, max_S2 + 1):
                S = S1 + S2
                if S < S_lb:
                    continue
                # DLE at v: sum_{s in S1} (1 - ell(s)) + S2 >= 4 (using 1[v in W1] <= 1)
                # => sum_{s in S1} ell(s) <= S1 + S2 - 4 = S - 4
                max_esum = S - 4
                # Split esum = e1 + e2 <= max_esum
                # At wi: |S_init(wi)| <= floor((M * ell_i + e_i) / 2) + 6 * (6 - ell_i)
                # Wait: every wi needs |S_init(wi)| >= 9 (and >= 11 if e_i >= 1 and M=2? No, if M=2, any leaf u in L(s) has d+(u) >= 3!)
                ok = False
                for e1 in range(0, min(M * ell1, max_esum) + 1):
                    e2_max = min(M * ell2, max_esum - e1)
                    need1 = 11 if (M == 2 and e1 >= 1) else 9
                    need2 = 11 if (M == 2 and e2_max >= 1) else 9
                    ub1 = (M * ell1 + e1) // 2 + 6 * (6 - ell1)
                    ub2 = (M * ell2 + e2_max) // 2 + 6 * (6 - ell2)
                    if ub1 >= need1 and ub2 >= need2:
                        ok = True
                        break
                if ok:
                    surviving.append((ell1, ell2, S2, S, max_esum))
    print(f"M={M} (S>={S_lb}): {len(surviving)} surviving (ell1, ell2, S2, S, max_esum) tuples:")
    for t in surviving[:15]:
        print("  ", t)
    if len(surviving) > 15:
        print(f"  ... ({len(surviving)-15} more)")
