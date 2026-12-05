import random
from fractions import Fraction
from explore_l204 import (
    all_qks, count_sp_and_ks, is_oriented, is_sc,
    is_source_free, is_irredundant_kernel
)
from probe_k4_and_triangle import verify_jss

# Inspect why D10_disj_ori had KS=2:
out10 = [224, 704, 384, 16, 1, 130, 36, 72, 1, 129]
qks = all_qks(10, out10)
full = (1 << 10) - 1
print("Current out10 KS pairs:")
for i in range(len(qks)):
    for j in range(i+1, len(qks)):
        q1, c1 = qks[i]
        q2, c2 = qks[j]
        if (q1 & q2) == 0 and (c1 | c2) == full and ((q1 | q2) & 0b1111) == 0b1111:
            print("  KS:", [x for x in range(10) if (q1>>x)&1], [x for x in range(10) if (q2>>x)&1])

# Notice: [0, 2, 3] was a QK because 0->5,6,7; 2->7,8; 3->4; AND 0->6->9? Wait: we deleted 6->9!
# Let's print the QKs of out10 that contain 0!
print("QKs containing 0:")
for q, _ in qks:
    if q & 1:
        print(" ", [x for x in range(10) if (q>>x)&1])

# Search 2-arc edits on out10 (preserving ori, SF, irredK, pairwise-disjoint A_i) for KS=0!
# Also check: in out10, 0 -> {5, 6, 7}, so 0->5->1, 0->6->2, 0->7->3!
# That's why [0, 2, 3] or [0, 1, 3] can cover 1, 2, 3!
# Wait: why did L200_n12 have 0 ONLY in [0, 1, 2, 3]?
# In L200_n12, 0 -> [5, 7], 6 -> 0 (blocking 6 from 0!), and 0 did NOT go to 6!
# When we deleted 6->0 and added 0->6, 0 -> 6 -> 2 let [0, 3, ...] 2-cover 2!
# What if instead of 0->6, we make 1->6, 2->8 (priv to 2), 6->10?
# Let's check 1- and 2-arc edits on out10, and also on L200_n12 minus {9, 11} without 6->0!
w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
w12_d = list(w12)
w12_d[6] &= ~(1 << 0)
keep = [v for v in range(12) if v not in (9, 11)]
idx = {v: i for i, v in enumerate(keep)}
base10 = [0] * 10
for u in keep:
    for v in keep:
        if (w12_d[u] >> v) & 1:
            base10[idx[u]] |= (1 << idx[v])

def check_pairwise_disjoint(n, out):
    seen = 0
    for k in range(4):
        ak = 0
        for u in range(n):
            if (out[u] >> k) & 1:
                ak |= (1 << u)
        if seen & ak:
            return False
        seen |= ak
    return True

# Try random oriented perturbations around base10 (preserving pairwise-disjoint A_i)
rng = random.Random(204)
best = None
for trial in range(4000):
    cand = list(base10)
    # flip 1..4 arcs (u, v) with v >= 4
    for _ in range(rng.randint(1, 4)):
        u = rng.randrange(10)
        v = rng.randrange(4, 10)
        if u == v: continue
        if (cand[u] >> v) & 1:
            cand[u] &= ~(1 << v)
        elif not ((cand[v] >> u) & 1):
            cand[u] |= (1 << v)
    if not is_oriented(10, cand) or not is_source_free(10, cand) or not is_irredundant_kernel(10, cand, 0b1111):
        continue
    if not check_pairwise_disjoint(10, cand):
        continue
    qks_c, sp_c, ks_c = count_sp_and_ks(10, cand, 0b1111)
    if ks_c == 0:
        # Test adding P7 to hub 0
        cand17 = cand + [0] * 7
        for x in range(10, 17):
            cand17[0] |= (1 << x)
        for i in range(7):
            for d in (1, 2, 4):
                cand17[10 + i] |= (1 << (10 + (i + d) % 7))
        qks17, sp17, ks17 = count_sp_and_ks(17, cand17, 0b1111)
        if sp17 == 0:
            print(f"\nFOUND D10_disj_ori (trial {trial}): |QKs|={len(qks_c)}, SP={sp_c}, KS={ks_c}, SC={is_sc(10, cand)}")
            print(f"  out10 = {cand}")
            A10 = [[u for u in range(10) if (cand[u] >> k) & 1] for k in range(4)]
            print(f"  A_i = {A10}")
            print(f"  => D17_disj_ori: ori={is_oriented(17, cand17)}, SF={is_source_free(17, cand17)}, irredK={is_irredundant_kernel(17, cand17, 0b1111)}, |QKs|={len(qks17)}, SP={sp17}, KS={ks17}")
            # Find JSS on D17_disj_ori
            bq = {}
            for q, _ in qks17:
                bq.setdefault(q & ((1<<10)-1), []).append(q >> 10)
            fp7 = [b for b, ps in bq.items() if all((1<<i) in ps for i in range(7))]
            for i in range(len(fp7)):
                for j in range(i+1, len(fp7)):
                    dist = [(b | (1<<v), Fraction(1, 14)) for b in (fp7[i], fp7[j]) for v in range(10, 17)]
                    ok, mi, mc = verify_jss(17, cand17, dist)
                    if ok:
                        print(f"  => D17_disj_ori JSS: ok={ok}, max_in={mi}, min_cov={mc}, bases={[x for x in range(10) if (fp7[i]>>x)&1]}, {[x for x in range(10) if (fp7[j]>>x)&1]}")
                        break
                else:
                    continue
                break
            best = (cand, cand17)
            break
if not best:
    print("No KS=0 found in 4000 perturbations.")
