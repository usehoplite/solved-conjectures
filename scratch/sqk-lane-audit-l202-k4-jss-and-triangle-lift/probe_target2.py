import random
from fractions import Fraction
from explore_l204 import (
    all_qks, count_sp_and_ks, is_oriented, is_sc,
    is_source_free, is_irredundant_kernel, build_D14
)
from probe_k4_and_triangle import verify_jss
from probe_k4_construct import make_D18_ori_SC

# 1. Verify exact Fraction JSS on D14
d14 = build_D14()
dist14 = []
for base in [(1<<2)|(1<<4), (1<<0)|(1<<5), (1<<1)|(1<<6)]:
    for v in range(7, 14):
        dist14.append((base | (1<<v), Fraction(1, 21)))
ok14, min_in14, min_cov14 = verify_jss(14, d14, dist14)
print(f"D14 JSS: ok={ok14}, max_in={min_in14}, min_cov={min_cov14}")

# 2. Verify exact Fraction JSS on D18_ori_SC (from L200_n12 - {9} + P7)
d18 = make_D18_ori_SC()
qks18 = all_qks(18, d18)
# Inspect QKs of D18_ori_SC without P7 (or with P7)
base_qks_18 = {}
for q, _ in qks18:
    b = q & ((1 << 11) - 1)
    p = q >> 11
    base_qks_18.setdefault(b, []).append(p)
print(f"D18_ori_SC: |QKs|={len(qks18)}, distinct base parts={len(base_qks_18)}")
for b, ps in sorted(base_qks_18.items()):
    print("  base:", [i for i in range(11) if (b>>i)&1], "P7_count:", len(ps))

# Try JSS on D18_ori_SC using uniform over P7 for bases that accept all 7 vertices of P7!
# Look at the bases in L200_n12: [3, 6], [2, 4, 5], [1, 4, 8], [1, 3, 8], [1, 2, 4], etc.
# Let's test mixing: 1/2 on ([3, 6] + P7) and 1/2 on ([1, 2, 4] + P7) or similar!
# Actually check which bases have P7_count == 7:
full_p7_bases = [b for b, ps in base_qks_18.items() if len(ps) >= 7 and all((1<<i) in ps for i in range(7))]
print("Full-P7 bases:", [[i for i in range(11) if (b>>i)&1] for b in full_p7_bases])
# Try simple equal-weight pairs/triples of full-P7 bases!
found_jss18 = False
for i in range(len(full_p7_bases)):
    for j in range(i+1, len(full_p7_bases)):
        b1, b2 = full_p7_bases[i], full_p7_bases[j]
        dist = []
        for b in (b1, b2):
            for v in range(11, 18):
                dist.append((b | (1<<v), Fraction(1, 14)))
        ok, mi, mc = verify_jss(18, d18, dist)
        if ok:
            print(f"D18_ori_SC JSS (2-base x P7): ok={ok}, max_in={mi}, min_cov={mc}, bases={[i for i in range(11) if (b1>>i)&1]}, {[i for i in range(11) if (b2>>i)&1]}")
            found_jss18 = True
            break
    if found_jss18:
        break

# 3. Find D10_disj_ori (n=10, ori, pairwise-disjoint A_i, KS=0) and D17_disj_ori (n=17, SP=0)!
# Wait: why didn't our earlier random search find D10_disj_ori?
# Because we fixed A0={4}, A1={5}, A2={6}, A3={7} with 4->5->6->4, AND let 0..3 -> 4..9 randomly.
# Let's check what happens when A0={4}, A1={5}, A2={6}, A3={7,8,9} OR A0={4,5}, A1={6,7}, A2={8}, A3={9}
# with the EXACT mechanism from L200_n12:
# In L200_n12, hub=0 had A0={4,6,8,10,11} overlapping A2={6}!
# To make A0 DISJOINT from A2, just SPLIT vertex 6 into 6a (in A2) and 6b (in A0), OR
# simply delete the arc 6->0 from L200_n12!!
# WAIT A SECOND!! CHECK L200_n12 WITH ARC 6->0 DELETED!!
w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
w12_disj = list(w12)
w12_disj[6] &= ~(1 << 0)  # delete 6 -> 0!
# Check pairwise disjointness of A0, A1, A2, A3!
A = [[u for u in range(12) if (w12_disj[u] >> k) & 1] for k in range(4)]
print("\nL200_n12 minus (6->0): A_i =", A)
qks, sp, ks = count_sp_and_ks(12, w12_disj, 0b1111)
print(f"  ori={is_oriented(12, w12_disj)}, SF={is_source_free(12, w12_disj)}, irredK={is_irredundant_kernel(12, w12_disj, 0b1111)}, |QKs|={len(qks)}, SP={sp}, KS={ks}")
# Also delete sink 9 (and 10 or 11 if redundant) to get n=10!
for drop in [[9, 10], [9, 11], [9, 8], [9, 4], [9]]:
    keep = [v for v in range(12) if v not in drop]
    idx = {v: i for i, v in enumerate(keep)}
    m = len(keep)
    out = [0] * m
    for u in keep:
        for v in keep:
            if (w12_disj[u] >> v) & 1:
                out[idx[u]] |= (1 << idx[v])
    if not is_source_free(m, out) or not is_irredundant_kernel(m, out, 0b1111):
        continue
    qks_m, sp_m, ks_m = count_sp_and_ks(m, out, 0b1111)
    print(f"  drop {drop} (n={m}): ori={is_oriented(m, out)}, |QKs|={len(qks_m)}, SP={sp_m}, KS={ks_m}")
    if ks_m == 0:
        # Add P7 in N^+_priv(0) -> n = m + 7!
        out_p7 = out + [0] * 7
        for v in range(m, m + 7):
            out_p7[0] |= (1 << v)
        for i in range(7):
            for d in (1, 2, 4):
                out_p7[m + i] |= (1 << (m + (i + d) % 7))
        qks_p, sp_p, ks_p = count_sp_and_ks(m + 7, out_p7, 0b1111)
        print(f"    +P7 (n={m+7}): ori={is_oriented(m+7, out_p7)}, SF={is_source_free(m+7, out_p7)}, irredK={is_irredundant_kernel(m+7, out_p7, 0b1111)}, |QKs|={len(qks_p)}, SP={sp_p}, KS={ks_p}")
