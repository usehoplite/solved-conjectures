import random
from fractions import Fraction
from explore_l204 import (
    all_qks, count_sp_and_ks, is_oriented, is_sc,
    is_source_free, is_irredundant_kernel, build_D14
)
from probe_k4_and_triangle import verify_jss

# 1. Build D10_disj_ori from L200_n12 minus (6->0), plus (0->6), drop [9, 11]!
w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
w12_disj = list(w12)
w12_disj[6] &= ~(1 << 0)  # delete 6 -> 0
w12_disj[0] |= (1 << 6)   # add 0 -> 6 (blocks {0, 6}!)

keep = [v for v in range(12) if v not in (9, 11)]
idx = {v: i for i, v in enumerate(keep)}
d10_disj = [0] * 10
for u in keep:
    for v in keep:
        if (w12_disj[u] >> v) & 1:
            d10_disj[idx[u]] |= (1 << idx[v])

A10 = [[u for u in range(10) if (d10_disj[u] >> k) & 1] for k in range(4)]
qks10, sp10, ks10 = count_sp_and_ks(10, d10_disj, 0b1111)
print(f"D10_disj_ori: ori={is_oriented(10, d10_disj)}, SF={is_source_free(10, d10_disj)}, irredK={is_irredundant_kernel(10, d10_disj, 0b1111)}, SC={is_sc(10, d10_disj)}")
print(f"  A_i={A10} (pairwise disjoint={len(set(sum(A10, []))) == sum(len(a) for a in A10)})")
print(f"  |QKs|={len(qks10)}, SP={sp10}, KS={ks10}")

# 2. Build D17_disj_ori by adding P7 in N^+_priv(0)
d17_disj = d10_disj + [0] * 7
for v in range(10, 17):
    d17_disj[0] |= (1 << v)
for i in range(7):
    for d in (1, 2, 4):
        d17_disj[10 + i] |= (1 << (10 + (i + d) % 7))

A17 = [[u for u in range(17) if (d17_disj[u] >> k) & 1] for k in range(4)]
qks17, sp17, ks17 = count_sp_and_ks(17, d17_disj, 0b1111)
print(f"\nD17_disj_ori: ori={is_oriented(17, d17_disj)}, SF={is_source_free(17, d17_disj)}, irredK={is_irredundant_kernel(17, d17_disj, 0b1111)}, SC={is_sc(17, d17_disj)}")
print(f"  A_i={A17} (pairwise disjoint={len(set(sum(A17, []))) == sum(len(a) for a in A17)})")
print(f"  |QKs|={len(qks17)}, SP={sp17}, KS={ks17}")

# Find exact Fraction JSS on D17_disj_ori
base_qks_17 = {}
for q, _ in qks17:
    b = q & ((1 << 10) - 1)
    p = q >> 10
    base_qks_17.setdefault(b, []).append(p)
full_p7_17 = [b for b, ps in base_qks_17.items() if all((1<<i) in ps for i in range(7))]
for i in range(len(full_p7_17)):
    for j in range(i + 1, len(full_p7_17)):
        b1, b2 = full_p7_17[i], full_p7_17[j]
        dist = [(b | (1 << v), Fraction(1, 14)) for b in (b1, b2) for v in range(10, 17)]
        ok, mi, mc = verify_jss(17, d17_disj, dist)
        if ok:
            print(f"  D17_disj_ori JSS (2-base x P7): ok={ok}, max_in={mi}, min_cov={mc}, bases={[x for x in range(10) if (b1>>x)&1]}, {[x for x in range(10) if (b2>>x)&1]}")
            break
    else:
        continue
    break

# 3. Test adversarial D14 + arcs between P7 and C3!
# Partition P7 into 3 parts: {7,8} -> {4,5} & 6->{7,8}; {9,10} -> {5,6} & 4->{9,10}; {11,12,13} -> {6,4} & 5->{11,12,13}
d14_adv = build_D14()
for v in (7, 8):
    d14_adv[v] |= (1 << 4) | (1 << 5)
    d14_adv[6] |= (1 << v)
for v in (9, 10):
    d14_adv[v] |= (1 << 5) | (1 << 6)
    d14_adv[4] |= (1 << v)
for v in (11, 12, 13):
    d14_adv[v] |= (1 << 6) | (1 << 4)
    d14_adv[5] |= (1 << v)
qks_a, sp_a, ks_a = count_sp_and_ks(14, d14_adv, 0b1111)
print(f"\nD14_adv (P7 <-> C3): SF={is_source_free(14, d14_adv)}, irredK={is_irredundant_kernel(14, d14_adv, 0b1111)}, SC={is_sc(14, d14_adv)}, |QKs|={len(qks_a)}, SP={sp_a}")
# Test our 1/4*K + 1/4*{2,4} + 1/4*{0,5} + 1/4*{1,6} JSS distribution!
dist_adv = [
    (0b1111, Fraction(1, 4)),
    ((1<<2)|(1<<4), Fraction(1, 4)),
    ((1<<0)|(1<<5), Fraction(1, 4)),
    ((1<<1)|(1<<6), Fraction(1, 4)),
]
ok_a, mi_a, mc_a = verify_jss(14, d14_adv, dist_adv)
print(f"  D14_adv 1/4*(K + 3 bases) JSS: ok={ok_a}, max_in={mi_a}, min_cov={mc_a}")
