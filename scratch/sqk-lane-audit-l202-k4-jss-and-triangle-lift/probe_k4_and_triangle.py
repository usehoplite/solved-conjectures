import random
from fractions import Fraction
from explore_l204 import (
    all_qks, count_sp_and_ks, is_oriented, is_sc,
    is_source_free, is_irredundant_kernel
)

def verify_jss(n, out, dist):
    # dist is list of (q_mask, Fraction weight)
    assert sum(w for _, w in dist) == 1
    full = (1 << n) - 1
    in_prob = [Fraction(0)] * n
    cov_prob = [Fraction(0)] * n
    for q, w in dist:
        assert w >= 0
        # verify QK
        c1 = q
        for u in range(n):
            if (q >> u) & 1:
                assert (out[u] & q) == 0, f"Not IS: {bin(q)}"
                c1 |= out[u]
        c2 = c1
        for u in range(n):
            if (c1 >> u) & 1:
                c2 |= out[u]
        assert c2 == full, f"Not QK: {bin(q)}"
        for v in range(n):
            if (q >> v) & 1:
                in_prob[v] += w
            if (c1 >> v) & 1:
                cov_prob[v] += w
    max_in = max(in_prob)
    min_cov = min(cov_prob)
    return max_in <= Fraction(1, 2) and min_cov >= Fraction(1, 2), max_in, min_cov

# 1. Test D10_disj_ori: K={0,1,2,3}, pairwise-disjoint A_i, oriented, KS=0!
# Let's construct it cleanly:
# K = {0,1,2,3}.
# A0={4}, A1={5}, A2={6} with 4->5->6->4, 4->0, 5->1, 6->2.
# 0->5, 1->6, 2->4? No, remember if 0->5 then {0, 1, 3} was a QK when 3->...
# Instead: 0->7 (priv to 0), 1->8 (priv to 1), 2->9 (priv to 2), 3->4,5,6!
# Now A3 must be disjoint from {4,5,6}, so A3 subset {7,8,9}!
# Earlier we had A3={7,8,9} and 7->8->9->7, which let 2->9->7 2-cover 7!
# What if A3 = {7} ONLY, and 7->3, AND 4->7? No, 3->4->7 would 2-cover 7!
# Wait: to stop 3->4->7, NO arc from {4,5,6} to {7,8,9}!
# And to stop 0->7->8 from 2-covering 8, NO arc from 7 to 8, 8 to 9, 9 to 7!
# Wait: if NO arcs inside {7,8,9} and NO arcs from {4,5,6} to {7,8,9}, what stops {7,8,9} from being a QK?
# If 7->3 ONLY (not 8,9->3), and 8,9 are NOT in A3: then {7,8,9} does NOT 2-cover 0,1,2 UNLESS 8->4, 9->5!
# Wait: if 8->4, 9->5, 7->6, then {7,8,9} 2-covers 0,1,2 AND 7->3 1-covers 3 -> QK disj from K!
# So instead put 8->4, 9->4 (NOT 5,6!), and 7->4! Then {7,8,9} misses 1,2 (dist 3: 7->4->5->1)!
# Let's test THAT!
def make_D10_disj_ori_v2():
    # K={0,1,2,3}
    # 0->7, 1->8, 2->9 (private to 0,1,2!)
    # 3->4, 5, 6
    # 4->0, 5->1, 6->2, 4->5->6->4
    # 7->3 (so A3 = {7}, pairwise disjoint from {4},{5},{6}!)
    # 7->4, 8->4, 9->4? Wait: then 7->4->5, 7->4->0; what covers 8, 9? Only 1->8, 2->9!
    # Wait: is 8,9 covered by Q = {0, 5}? 0->7, 5->1->8 (2-covers 8!), misses 9!
    # Let's check QKs of this 10v digraph!
    n = 10
    out = [0] * n
    out[0] |= (1 << 7) | (1 << 5)
    out[1] |= (1 << 8) | (1 << 6)
    out[2] |= (1 << 9) | (1 << 4)
    out[3] |= (1 << 4) | (1 << 5) | (1 << 6)
    out[4] |= (1 << 0) | (1 << 5)
    out[5] |= (1 << 1) | (1 << 6)
    out[6] |= (1 << 2) | (1 << 4)
    out[7] |= (1 << 3) | (1 << 4)
    out[8] |= (1 << 3) | (1 << 5)
    out[9] |= (1 << 3) | (1 << 6)
    return out

# Check D10_v2 without 0->5, 1->6, 2->4:
def make_D10_disj_ori_clean():
    # K={0,1,2,3}, A0={4}, A1={5}, A2={6}, A3={7,8,9}
    # 0->7, 1->8, 2->9; 3->4,5,6; 4->0,5; 5->1,6; 6->2,4;
    # 7->3,4,5? Wait: if 7->3, 8->3, 9->3, and 4->8, 5->9, 6->7? No, 3->4->8 covers 8!
    # Instead: 7->4, 8->5, 9->6, AND NO 0->5, 1->6, 2->4!
    # Wait: if NO 0->5, 1->6, 2->4, and 7->4, 8->5, 9->6, what about {7,8,9}?
    # To stop {7,8,9} from being QK, put 7->8, 8->9, 9->7? No, earlier that let 2->9->7!
    # Put 7->8, 8->9, 9->7 AND remove 0->7, 1->8, 2->9? No, then 7,8,9 aren't covered by K!
    # WAIT: put 7->8, 8->9, 9->7 and have ONLY 0->7, 0->8, 0->9? No, then 1,2 have no priv out-nbrs!
    # Wait: put 7->3 ONLY (A3={7}), and 8,9 are private out-nbrs of 1,2, while 7 is private out-nbr of 0,
    # AND 4->8, 5->9, 6->7? Let's test small variations systematically!
    n = 10
    out = [0] * n
    out[0] |= (1 << 7)
    out[1] |= (1 << 8)
    out[2] |= (1 << 9)
    out[3] |= (1 << 4) | (1 << 5) | (1 << 6)
    out[4] |= (1 << 0) | (1 << 5)
    out[5] |= (1 << 1) | (1 << 6)
    out[6] |= (1 << 2) | (1 << 4)
    out[7] |= (1 << 3) | (1 << 4)
    out[8] |= (1 << 3) | (1 << 5)
    out[9] |= (1 << 3) | (1 << 6)
    return out

d10c = make_D10_disj_ori_clean()
qks10c, sp10c, ks10c = count_sp_and_ks(10, d10c, 0b1111)
print(f"D10_clean: ori={is_oriented(10, d10c)}, SF={is_source_free(10, d10c)}, irredK={is_irredundant_kernel(10, d10c, 0b1111)}, |QKs|={len(qks10c)}, SP={sp10c}, KS={ks10c}")
for q, _ in qks10c:
    print("  QK:", [i for i in range(10) if (q>>i)&1])

# Now check: in D10_clean, the ONLY QK with 3 is [0,1,2,3], AND the only disj QK is [7,8,9]!
# To kill [7,8,9] WITHOUT creating any QK with 3 (except [0,1,2,3]):
# Just make 7->8 (and 8->9? No, ONLY 7->8! Wait: 0->7->8 lets {0,2,3} 2-cover 8!).
# Instead, don't put 0->7; put 0->4? No, 4->0! Put 0->5 (priv? no, 3->5), 0->8, 1->9, 2->7!
# Wait: if 0->8, 1->9, 2->7 and 7->4, 8->5, 9->6: still {7,8,9} is an IS.
# How to kill {7,8,9} being an IS? Put 7->8, 8->9, 9->7 -> then {0,2,3} has 0->8->9, 2->7, 3->4,5,6 -> misses 1!
# Wait: 3->5->1 ALREADY 2-covers 1!!
# AHA! THAT'S WHY! Let's just search over ALL oriented K={0,1,2,3} with pairwise-disjoint A_i (A0={4}, A1={5}, A2={6}, A3={7}) on n=10!
def search_disj_ori_free():
    rng = random.Random(77)
    for trial in range(5000):
        n = 10
        out = [0] * n
        # A0={4}, A1={5}, A2={6}, A3={7} (pairwise disjoint!)
        # 4->0, 5->1, 6->2, 7->3, 4->5->6->4
        out[4] |= (1 << 0) | (1 << 5)
        out[5] |= (1 << 1) | (1 << 6)
        out[6] |= (1 << 2) | (1 << 4)
        out[7] |= (1 << 3)
        # 3 -> 4,5,6? No, let K -> {4..9} be random (oriented, K out-kernel, A_i exact!)
        for v in range(4, 10):
            k = rng.randrange(4)
            if (out[v] >> k) & 1:
                k = (k + 1) % 4
            out[k] |= (1 << v)
            for k2 in range(4):
                if not ((out[v] >> k2) & 1) and rng.random() < 0.25:
                    out[k2] |= (1 << v)
        # optional 8,9 -> 3 (stays pairwise disjoint!)
        if rng.random() < 0.5 and not ((out[3] >> 8) & 1): out[8] |= (1 << 3)
        if rng.random() < 0.5 and not ((out[3] >> 9) & 1): out[9] |= (1 << 3)
        # random oriented arcs among 4..9
        for u in range(4, 10):
            for v in range(u + 1, 10):
                if (u, v) in [(4, 5), (5, 6), (4, 6)]:
                    continue
                r = rng.random()
                if r < 0.33:
                    out[u] |= (1 << v)
                elif r < 0.66:
                    out[v] |= (1 << u)
        if not is_oriented(n, out) or not is_irredundant_kernel(n, out, 0b1111):
            continue
        qks, sp, ks = count_sp_and_ks(n, out, 0b1111)
        if ks == 0:
            disj = [q for q, _ in qks if (q & 0b1111) == 0]
            print(f"FOUND D10_disj_ori (trial {trial}): |QKs|={len(qks)}, disj={len(disj)}, SP={sp}, KS={ks}, SC={is_sc(n, out)}")
            print("  out =", out)
            # Try adding P7 in N^+_priv(k) for each k in 0..3
            for hub in range(4):
                out17 = out + [0] * 7
                for v in range(10, 17):
                    out17[hub] |= (1 << v)
                for i in range(7):
                    for d in (1, 2, 4):
                        out17[10 + i] |= (1 << (10 + (i + d) % 7))
                qks17, sp17, ks17 = count_sp_and_ks(17, out17, 0b1111)
                if sp17 == 0:
                    print(f"  => D17_disj_ori (hub={hub}): ori={is_oriented(17, out17)}, SF={is_source_free(17, out17)}, irredK={is_irredundant_kernel(17, out17, 0b1111)}, |QKs|={len(qks17)}, SP={sp17}, KS={ks17}")
                    return out, out17
    return None, None

search_disj_ori_free()

# 2. Test Triangle K3+K1 under (*): can a digraph with K3+K1 in G_ov EVER have 0 QKs disjoint from K?
def probe_triangle_k3_k1(trials=3000):
    rng = random.Random(999)
    found = 0
    for t in range(trials):
        n = rng.choice([8, 9, 10])
        out = [0] * n
        # K = {0,1,2,3}, x=4 in A0&A1, y=5 in A1&A2, z=6 in A0&A2, w=7 in A3
        out[4] |= (1 << 0) | (1 << 1)
        out[5] |= (1 << 1) | (1 << 2)
        out[6] |= (1 << 0) | (1 << 2)
        out[7] |= (1 << 3)
        # K is out-kernel
        for v in range(4, n):
            out[rng.randrange(4)] |= (1 << v)
        # make 4,5,6,7 a tournament or dense to try to kill QKs disjoint from K
        for u in range(4, n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.45:
                    out[u] |= (1 << v)
                elif r < 0.90:
                    out[v] |= (1 << u)
        qks = all_qks(n, out)
        disj = [q for q, _ in qks if (q & 0b1111) == 0]
        if len(disj) == 0:
            found += 1
            if found == 1:
                _, sp, _ = count_sp_and_ks(n, out, 0b1111)
                print(f"\nFOUND Triangle K3+K1 with 0 disj QKs! n={n}, |QKs|={len(qks)}, SP={sp>0}")
                print("  out =", out)
    print(f"Triangle K3+K1 probe: {found}/{trials} had 0 disj QKs.")

probe_triangle_k3_k1(3000)
