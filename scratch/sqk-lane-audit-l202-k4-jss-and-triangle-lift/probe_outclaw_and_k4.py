import random
from explore_l204 import (
    all_qks, count_sp_and_ks, is_oriented, is_sc,
    is_source_free, is_irredundant_kernel
)

# 1. Test Out-Claw {w -> x, y} 1-Cover QK Lemma on 3000 random digraphs (including sources, digons, sinks!)
def test_outclaw(trials=3000):
    rng = random.Random(204)
    fails = 0
    for t in range(trials):
        n = rng.choice([5, 6, 7, 8, 9])
        out = [0] * n
        # w = 0 -> x = 1, y = 2
        out[0] |= (1 << 1) | (1 << 2)
        for u in range(n):
            for v in range(n):
                if u == v: continue
                if u == 0 and v in (1, 2): continue
                if rng.random() < 0.35:
                    out[u] |= (1 << v)
        qks = all_qks(n, out)
        ok = any((c1 & 0b111) == 0b111 for _, c1 in qks)
        if not ok:
            fails += 1
            if fails == 1:
                print(f"OUT-CLAW COUNTEREXAMPLE! n={n}, out={out}")
    print(f"Out-Claw {{w->x,y}} 1-Cover QK Lemma: {fails}/{trials} failures.")

test_outclaw(3000)

# 2. Test Subcase B2 (S4* pairwise-disjoint A_i, |A_i|=1) 3+1 Pure Kernel-Splitting on 300 random graphs!
def test_subcase_b2(trials=300):
    rng = random.Random(204)
    tested = 0
    ks_31_ok = 0
    for t in range(trials * 5):
        if tested >= trials: break
        n = rng.choice([8, 9, 10])
        out = [0] * n
        # K = {0,1,2,3}, A0={4}, A1={5}, A2={6}, A3={7}
        out[4] |= (1 << 0)
        out[5] |= (1 << 1)
        out[6] |= (1 << 2)
        out[7] |= (1 << 3)
        # S4* on {4,5,6,7}: 4->5->6->7->4 + digons 4<->6, 5<->7
        out[4] |= (1 << 5) | (1 << 6)
        out[5] |= (1 << 6) | (1 << 7)
        out[6] |= (1 << 7) | (1 << 4)
        out[7] |= (1 << 4) | (1 << 5)
        # K out-kernel (don't add extra arcs into K!)
        for v in range(4, n):
            out[rng.randrange(4)] |= (1 << v)
            for k in range(4):
                if rng.random() < 0.25:
                    out[k] |= (1 << v)
        # random arcs involving extra vertices 8..n-1
        for u in range(4, n):
            for v in range(4, n):
                if u == v or (u < 8 and v < 8): continue
                if rng.random() < 0.35:
                    out[u] |= (1 << v)
        if not is_source_free(n, out) or not is_irredundant_kernel(n, out, 0b1111):
            continue
        qks = all_qks(n, out)
        if any((q & 0b1111) == 0 for q, _ in qks):
            continue
        tested += 1
        # Check 3+1 Pure Kernel-Splitting
        full = (1 << n) - 1
        has_31 = False
        for i in range(len(qks)):
            q1, c1 = qks[i]
            k1 = (q1 & 0b1111).bit_count()
            if k1 not in (1, 3): continue
            for j in range(i + 1, len(qks)):
                q2, c2 = qks[j]
                if (q1 & q2) == 0 and ((q1 | q2) & 0b1111) == 0b1111 and (c1 | c2) == full:
                    has_31 = True
                    break
            if has_31: break
        if has_31:
            ks_31_ok += 1
    print(f"Subcase B2 (S4*): 3+1 Pure KS verified on {ks_31_ok}/{tested} no-disj-QK digraphs.")

test_subcase_b2(300)

# 3. Check 1-kernel QK counts across |K|=4 digraphs with KS = 0!
def probe_ks0_1kernel(trials=5000):
    rng = random.Random(777)
    ks0_cnt = 0
    k1_dist = {}
    for t in range(trials):
        n = rng.choice([8, 9, 10])
        out = [0] * n
        # 3-cycle on {4,5,6}
        out[4] |= (1 << 0) | (1 << 5)
        out[5] |= (1 << 1) | (1 << 6)
        out[6] |= (1 << 2) | (1 << 4)
        # hub = 3 overlaps {4,5,6}
        out[4] |= (1 << 3)
        out[5] |= (1 << 3)
        out[6] |= (1 << 3)
        out[0] |= (1 << 4)
        out[1] |= (1 << 5)
        out[2] |= (1 << 6)
        out[3] |= (1 << 7)
        for v in range(7, n):
            out[3] |= (1 << v)
            if rng.random() < 0.5: out[v] |= (1 << 3)
        for u in range(4, n):
            for v in range(4, n):
                if u == v or (u < 7 and v < 7): continue
                if rng.random() < 0.35:
                    out[u] |= (1 << v)
        if not is_source_free(n, out) or not is_irredundant_kernel(n, out, 0b1111):
            continue
        qks, sp, ks = count_sp_and_ks(n, out, 0b1111)
        if ks == 0:
            ks0_cnt += 1
            has_1k = [any((q & 0b1111) == (1 << k) for q, _ in qks) for k in range(4)]
            cnt = sum(has_1k)
            k1_dist[cnt] = k1_dist.get(cnt, 0) + 1
    print(f"KS=0 |K|=4 probe: {ks0_cnt} found, 1-kernel QK count dist = {sorted(k1_dist.items())}")

probe_ks0_1kernel(2000)
