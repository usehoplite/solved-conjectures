import random
from fractions import Fraction
from explore_l204 import (
    all_qks, count_sp_and_ks, is_oriented, is_sc,
    is_source_free, is_irredundant_kernel
)
from probe_k4_and_triangle import verify_jss

# 1. First inspect why D10_disj_ori had KS=1 and get KS=0 + D17_disj_ori SP=0!
w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
w12_disj = list(w12)
w12_disj[6] &= ~(1 << 0)  # delete 6 -> 0
w12_disj[0] |= (1 << 6)   # add 0 -> 6
keep = [v for v in range(12) if v not in (9, 11)]
idx = {v: i for i, v in enumerate(keep)}
d10_disj = [0] * 10
for u in keep:
    for v in keep:
        if (w12_disj[u] >> v) & 1:
            d10_disj[idx[u]] |= (1 << idx[v])

qks10 = all_qks(10, d10_disj)
full10 = (1 << 10) - 1
print("D10_disj_ori KS pairs:")
for i in range(len(qks10)):
    for j in range(i+1, len(qks10)):
        q1, c1 = qks10[i]
        q2, c2 = qks10[j]
        if (q1 & q2) == 0 and (c1 | c2) == full10 and ((q1 | q2) & 0b1111) == 0b1111:
            print("  KS:", [x for x in range(10) if (q1>>x)&1], [x for x in range(10) if (q2>>x)&1])

# Try deleting/adding 1 arc to kill that KS pair while keeping ori, SF, irredK, pairwise-disjoint A_i!
found_d10 = None
for u in range(10):
    for v in range(10):
        if u == v or (u < 4 and v < 4):
            continue
        if v < 4:
            continue  # don't change A_i
        for flip in (0, 1):
            cand = list(d10_disj)
            if flip == 0:
                if not ((cand[u] >> v) & 1): continue
                cand[u] &= ~(1 << v)
            else:
                if ((cand[u] >> v) & 1) or ((cand[v] >> u) & 1): continue
                cand[u] |= (1 << v)
            if not is_oriented(10, cand) or not is_source_free(10, cand) or not is_irredundant_kernel(10, cand, 0b1111):
                continue
            qks_c, sp_c, ks_c = count_sp_and_ks(10, cand, 0b1111)
            if ks_c == 0:
                # Test +P7 in N^+_priv(0)
                cand17 = cand + [0] * 7
                for x in range(10, 17):
                    cand17[0] |= (1 << x)
                for i in range(7):
                    for d in (1, 2, 4):
                        cand17[10 + i] |= (1 << (10 + (i + d) % 7))
                qks17, sp17, ks17 = count_sp_and_ks(17, cand17, 0b1111)
                if sp17 == 0:
                    print(f"FOUND EXACT D10_disj_ori (u={u},v={v},flip={flip}): |QKs|={len(qks_c)}, SP={sp_c}, KS={ks_c}, SC={is_sc(10, cand)}")
                    print(f"  out10 = {cand}")
                    print(f"  => D17_disj_ori: ori={is_oriented(17, cand17)}, SF={is_source_free(17, cand17)}, irredK={is_irredundant_kernel(17, cand17, 0b1111)}, |QKs|={len(qks17)}, SP={sp17}, KS={ks17}")
                    found_d10 = (cand, cand17)
                    break
        if found_d10:
            break
    if found_d10:
        break

# 2. Probe 1-kernel QK counts across |K|=4 digraphs satisfying (*) (no QK disjoint from K)!
def probe_k4_star(trials=2000):
    rng = random.Random(204)
    star_count = 0
    k1_counts = {}
    sp_fail = 0
    min_k1 = 4
    for t in range(trials):
        n = rng.choice([8, 9, 10])
        out = [0] * n
        # Build a |K|=4 digraph with 3-cycle on {4,5,6} to get high (*) hit rate
        out[4] |= (1 << 0) | (1 << 5)
        out[5] |= (1 << 1) | (1 << 6)
        out[6] |= (1 << 2) | (1 << 4)
        if rng.random() < 0.6:
            # Case A: hub = 3 overlaps {4,5,6}
            out[4] |= (1 << 3)
            if rng.random() < 0.7: out[5] |= (1 << 3)
            if rng.random() < 0.7: out[6] |= (1 << 3)
        else:
            # Case B: pairwise disjoint
            out[7] |= (1 << 3)
        # K out-kernel
        for v in range(4, n):
            out[rng.randrange(4)] |= (1 << v)
            for k in range(4):
                if rng.random() < 0.25:
                    out[k] |= (1 << v)
        for u in range(4, n):
            for v in range(4, n):
                if u != v and rng.random() < 0.35:
                    out[u] |= (1 << v)
        if not is_source_free(n, out) or not is_irredundant_kernel(n, out, 0b1111):
            continue
        qks = all_qks(n, out)
        disj = [q for q, _ in qks if (q & 0b1111) == 0]
        if len(disj) > 0:
            continue
        star_count += 1
        # Count how many k in {0,1,2,3} have a QK with Q & K == {k}
        has_1k = [any((q & 0b1111) == (1 << k) for q, _ in qks) for k in range(4)]
        cnt = sum(has_1k)
        k1_counts[cnt] = k1_counts.get(cnt, 0) + 1
        if cnt < min_k1:
            min_k1 = cnt
            if cnt < 3:
                _, sp, ks = count_sp_and_ks(n, out, 0b1111)
                print(f"  NOTE: |K|=4 (*) with only {cnt} 1-kernel QKs! n={n}, has_1k={has_1k}, SP={sp}, KS={ks}")
    print(f"\nProbe |K|=4 (*): {star_count}/{trials} satisfied (*), 1-kernel QK count dist = {sorted(k1_counts.items())}")

probe_k4_star(2000)
