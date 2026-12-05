import random
from fractions import Fraction
from explore_l204 import (
    all_qks, count_sp_and_ks, is_oriented, is_sc,
    is_source_free, is_irredundant_kernel
)

def build_D18_ori_SC():
    # Start from L200_n12 (oriented, 0 KS pairs) and replace the hub's private vertex with P7!
    # Let's check L200_n12: K={0,1,2,3}, hub=0 (A0={4,6,8,10,11}), A1={5}, A2={6}, A3={7}.
    # Actually even cleaner: take D14's structure and replace each digon (0<->4, 1<->5, 2<->6, 3<->P7):
    # To eliminate digons (0<->4, 1<->5, 2<->6):
    #   0->4, 4->0 becomes: 0->a0->4->0? No, keep 4->0, 5->1, 6->2, 4->5->6->4, 4,5,6->3.
    #   To cover 4,5,6 from K without digons:
    #   Put 0->7 (and 7->4? No, if 0->5, 1->6, 2->4, why did D14_ori have SP=24?)
    #   Let's check what SP pairs D14_ori had!
    pass

# First inspect SP pairs of D14_ori and D15_disj_ori
from explore_l204 import build_D14_ori, build_D14

d14o = build_D14_ori()
qks = all_qks(14, d14o)
full = (1 << 14) - 1
sps = []
for i in range(len(qks)):
    for j in range(i+1, len(qks)):
        if (qks[i][0] & qks[j][0]) == 0 and (qks[i][1] | qks[j][1]) == full:
            sps.append((qks[i][0], qks[j][0]))
print(f"D14_ori SP count={len(sps)}, sample:")
for a, b in sps[:5]:
    print(" ", [i for i in range(14) if (a>>i)&1], [i for i in range(14) if (b>>i)&1])

# Aha! Look at why D14_ori had SP: probably {0, 3, ...} or {0, 6} + {1, 2, 3}?
# Let's test replacing digons in D14 using 1 extra vertex per leaf (0->7->4->0, 1->8->5->1, 2->9->6->2) + 1 vertex for P7->10->3 (total 4+3+4+7 = 18 vertices = D18_ori_SC!!)
def make_D18_ori_SC():
    # K = {0, 1, 2, 3} (hub = 3)
    # C3 = {4, 5, 6}: 4->5->6->4; 4->0,3; 5->1,3; 6->2,3
    # Buffers for 0,1,2: b0=7, b1=8, b2=9:
    #   0->7->4 (oriented!), 1->8->5, 2->9->6
    #   Wait: K must 1-cover {4,5,6} too!
    #   How does K 1-cover 4,5,6 without digons?
    #   1->4, 2->5, 0->6! (Check: 4->0,3,5, NOT 1! So 1->4 is oriented!)
    #   Wait: if 1->4, then 1->4->0,3,5! So {1, 2, ...} might 2-cover 0!
    #   Let's check! What if 0->5, 1->6, 2->4 AND we add 7->0, 8->1, 9->2? No, that changes A_i!
    #   In L200_n12, how did it avoid SP? Let's check L200_n12's QKs!
    w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
    # Replace vertex 9 (sink in L200_n12, or add P7 in N^+(0) private!)
    # In L200_n12: N^+(0) = {5, 7}, N^+(1) = {6,7,9,10,11}, N^+(2) = {7,8,9,11}, N^+(3) = {4,9}.
    # Wait: vertex 4 is PRIVATE to 3, 5 is PRIVATE to 0, 6 is PRIVATE to 1, 8 is PRIVATE to 2!
    # Hub is 0 (A0 = {4, 6, 8, 10, 11}). Let's add P7 = {12..18} as private to 0, and remove sink 9!
    # Let's map L200_n12 - {9} (11 vertices: 0..8, 10, 11) + P7 (7 vertices) = 18 vertices!
    keep = [0,1,2,3,4,5,6,7,8,10,11]
    idx = {v: i for i, v in enumerate(keep)}
    n = 18
    out = [0] * n
    for u in keep:
        for v in keep:
            if (w12[u] >> v) & 1:
                out[idx[u]] |= (1 << idx[v])
    # P7 = 11..17, private to hub 0: 0 -> P7, and P7 -> 11 (which is idx[11]=10 -> 0!) to make it SC!
    for v in range(11, 18):
        out[0] |= (1 << v)
        out[v] |= (1 << idx[11])
    for i in range(7):
        for d in (1, 2, 4):
            out[11 + i] |= (1 << (11 + (i + d) % 7))
    return out

d18 = make_D18_ori_SC()
qks18, sp18, ks18 = count_sp_and_ks(18, d18, 0b1111)
print(f"\nD18_test: ori={is_oriented(18, d18)}, SF={is_source_free(18, d18)}, irredK={is_irredundant_kernel(18, d18, 0b1111)}, SC={is_sc(18, d18)}, |QKs|={len(qks18)}, SP={sp18}, KS={ks18}")

# Now test pairwise-disjoint A_i oriented (D10_disj_ori and D17_disj_ori):
# Wait: why did L200_n12 have KS=0? Because 0 in Q forced Q=K!
# Let's check QKs of L200_n12:
w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
qks12 = all_qks(12, w12)
print("\nL200_n12 QKs:")
for q, _ in qks12:
    print(" ", [i for i in range(12) if (q>>i)&1])

# Build D10_disj_ori (n=10, ori, pairwise-disjoint A_i, KS=0):
# K = {0, 1, 2, 3}.
# A0={4}, A1={5}, A2={6} with 4->5->6->4 (one-way 3-block cycle!).
# A3={7, 8, 9} with 4->7, 5->8, 6->9? Wait: if 0 in Q, we want 0 to NOT be in any KS pair!
# Actually in D10_disj_ori, hub=3: we want EVERY QK containing 3 to be K (or fail KS)!
# How to make 3 in Q block 4,5,6 WITHOUT putting 4,5,6 in A3?
# Put 3 -> 4, 5, 6! Wait: earlier 3 -> 4,5,6 made {3} a QK because 3->4->0, 3->5->1, 3->6->2!
# To stop {3} from being a QK, make 0,1,2 have private out-neighbors x0, x1, x2 NOT reached in 2 steps from 3!
# Wait: 3 -> 4 -> 0 -> x0 is distance 3! So {3} does NOT 2-cover x0, x1, x2!!
# CHECK THAT!! 4 (K) + 3 (4,5,6) + 3 (x0,x1,x2) = 10 vertices!!
# Wait: where is A3? Put x0, x1, x2 -> 3! (Wait: then A3 = {x0, x1, x2}, pairwise disjoint from {4}, {5}, {6}!!)
def make_D10_disj_ori():
    # K = {0,1,2,3}, A0={4}, A1={5}, A2={6}, A3={7,8,9}
    # 0->7, 1->8, 2->9 (private out-neighbors of 0,1,2!)
    # 7->3, 8->3, 9->3 (so A3 = {7,8,9}, disjoint from {4},{5},{6}!)
    # 3->4, 5, 6 (so 3 in Q blocks 4,5,6, AND K covers 4,5,6!)
    # 4->0, 5->1, 6->2, 4->5->6->4!
    # Also block {4, 7} etc.: 4->7,8,9; 5->7,8,9; 6->7,8,9 (so {4,5,6} => A3, NO IS hits {4,5,6} and A3!)
    n = 10
    out = [0] * n
    out[0] |= (1 << 7)
    out[1] |= (1 << 8)
    out[2] |= (1 << 9)
    out[3] |= (1 << 4) | (1 << 5) | (1 << 6)
    # 4->0, 5->1, 6->2, 4->5->6->4; 7->4, 8->5, 9->6 (no 3->6->9 2-step!), and 4->8,9; 5->9,7; 6->7,8?
    # Wait: if 4->8 and 5->9 and 6->7, then 3->6->7 still 2-covers 7!
    # Instead put ALL 7,8,9 -> 4,5,6? No, then {7} 1-covers 4,5,6 -> QK disj from K!
    # Put 7->4, 8->5, 9->6, and 7->5? Let's test 7->4,5; 8->5,6; 9->6,4 (each of 7,8,9 beats 2 of {4,5,6}, loses to 1? No, 4->8 still gives 3->4->8!)
    # Wait: to prevent 3->4->8, NO arc from {4,5,6} to {7,8,9}!
    # Only arcs from {7,8,9} to {4,5,6}, with each of 7,8,9 beating AT MOST 2 of {4,5,6} (e.g. 7->4,5; 8->5,6; 9->6,4):
    # Check {7, 6}: 7 not adj 6, 7->4->0, 7->5->1, 6->2, 7->3 -> QK disj from K!
    # Wait: why didn't {7, 6} work if 7->4,5 and 6->7? Oh, if 6->7 then 3->6->7!
    # Wait: what if 3 does NOT go to 4,5,6 — instead 0->5, 1->6, 2->4, AND 7,8,9->3, AND 4,5,6 -> 7,8,9?!
    # Then 3->7,8,9? No, 7,8,9->3 blocks 3 from {7,8,9}, and 3 does NOT go to 4,5,6!
    # Wait: if 3 does NOT go to 4,5,6, then {3, 4} IS independent!
    # Let's check: how can 3 block {4,5,6} WITHOUT 3->4->7?!
    # Have 3->4,5,6 AND NO arcs from {4,5,6} to {7,8,9}, AND put 7->4, 8->5, 9->6, AND 7->8->9->7 (a 3-cycle!)
    # Wait: if 7->4, 8->5, 9->6, then {7, 6} is independent: 7->3, 7->4->0, 7->8, 6->2, 6->4->5? No, 6->4->5 is dist 2, 5->1 is dist 3!
    # YES!! {7, 6} MISSES 1 (dist 3: 6->4->5->1, 7->4->5->1, 7->8->5->1)!
    out[4] |= (1 << 0) | (1 << 5)
    out[5] |= (1 << 1) | (1 << 6)
    out[6] |= (1 << 2) | (1 << 4)
    out[7] |= (1 << 3) | (1 << 4) | (1 << 8)
    out[8] |= (1 << 3) | (1 << 5) | (1 << 9)
    out[9] |= (1 << 3) | (1 << 6) | (1 << 7)
    return out

d10 = make_D10_disj_ori()
qks10, sp10, ks10 = count_sp_and_ks(10, d10, 0b1111)
print(f"\nD10_disj_ori: ori={is_oriented(10, d10)}, SF={is_source_free(10, d10)}, irredK={is_irredundant_kernel(10, d10, 0b1111)}, SC={is_sc(10, d10)}, |QKs|={len(qks10)}, SP={sp10}, KS={ks10}")

# Now add P7 = {10..16} in N^+_priv(3) to D10_disj_ori => n=17 = D17_disj_ori!
def make_D17_disj_ori():
    out = make_D10_disj_ori() + [0]*7
    for v in range(10, 17):
        out[3] |= (1 << v)
        out[v] |= (1 << 7) | (1 << 8) | (1 << 9) # optional for SC? First test without!
    # Wait: test without P7->7,8,9 first
    out = make_D10_disj_ori() + [0]*7
    for v in range(10, 17):
        out[3] |= (1 << v)
    for i in range(7):
        for d in (1, 2, 4):
            out[10 + i] |= (1 << (10 + (i + d) % 7))
    return out

d17 = make_D17_disj_ori()
qks17, sp17, ks17 = count_sp_and_ks(17, d17, 0b1111)
print(f"D17_disj_ori: ori={is_oriented(17, d17)}, SF={is_source_free(17, d17)}, irredK={is_irredundant_kernel(17, d17, 0b1111)}, SC={is_sc(17, d17)}, |QKs|={len(qks17)}, SP={sp17}, KS={ks17}")
