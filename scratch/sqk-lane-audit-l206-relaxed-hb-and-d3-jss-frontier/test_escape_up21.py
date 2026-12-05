from fractions import Fraction
from build_d14_and_target3 import is_sc, all_qks, count_sp, check_upgraded_thm21
from verify_d14_and_target3 import build_D14

# Let's test D14 + p=14 (3-blocked: 14 -> 4, 5, 6) + s=15 (in P_0) where:
#   - 14 -> 7 (so in P_7, 14 1-reaches {7}, 2-reaches {8, 9, 11}, and MISSES {10, 12, 13}!)
#   - {8, 9, 10, 11, 12, 13} -> 14 (Wait: in P_7, which vertices x have N^-_{P_7}[x] <= {8..13}?)
#     N^+[7] = {7, 8, 9, 11}, so x has 7 in N^-_{P_7}[x] iff x in {7, 8, 9, 11}!
#     Thus the residual HBs of 14 in P_7 are ONLY {10, 12, 13}!
#   - Now add s=15 (in P_0, 0 -> 15) with:
#     - 15 -> 10, 12, 13 (kills ALL THREE residual HBs 10, 12, 13 in F = P_7 u {15}!!),
#     - Wait: if 15 -> 10, 12, 13 and 14 is non-adj to 15, then {14, 15} WOULD 2-reach {10, 12, 13}!
#     - SO ADD A SECOND VERTEX t=16 (in P_0, 0 -> 16) with:
#       - 15 -> 10, 12 (kills 10, 12 as HBs; misses 13!),
#       - 16 -> 13 (kills 13 as HB; misses 10, 12!),
#       - 15 <-> 16 (digon! So {14, 15, 16} is NOT independent!!),
#       - AND make sure 15 does NOT 2-reach 13 (check: 10->13? In P_7, (13-10)=3 not in {1,2,4}, so 10 -/> 13! (13-12)=1 in {1,2,4}, so 12 -> 13!! Oops, 15 -> 12 -> 13 2-reaches 13!).
#       - Check which pair in {10, 12, 13} does NOT point to the third:
#         10 -> 11, 12, 7 (so 10 -> 12, NOT 13!)
#         12 -> 13, 7, 9 (so 12 -> 13, NOT 10!)
#         13 -> 7, 8, 10 (so 13 -> 10, NOT 12!)
#       - {10, 12, 13} is a C_3: 10 -> 12 -> 13 -> 10!!
#       - SO PUT **THREE** VERTICES {15, 16, 17} = A 3-CLIQUE (digon-clique!) in P_0:
#         - 15 -> 10 (kills HB 10; 15 -> 10 -> 12 2-reaches 12, MISSES 13!!),
#         - 16 -> 12 (kills HB 12; 16 -> 12 -> 13 2-reaches 13, MISSES 10!!),
#         - 17 -> 13 (kills HB 13; 17 -> 13 -> 10 2-reaches 10, MISSES 12!!),
#         - AND 14 is non-adj to {15, 16, 17}!
#         - Check {14, 15}: 14 reaches {7,8,9,11}, 15 reaches {15,16,17,10,12}, **MISSES 13**!!
#         - Check {14, 16}: **MISSES 10**!!
#         - Check {14, 17}: **MISSES 12**!!
#         - Check {14, 15, 16}: NOT INDEPENDENT (15 <-> 16)!!
#         - Check ANY residual HB in F = P_7 u {15, 16, 17}:
#           - For x in {7, 8, 9, 11}: 7 in N^-_F[x] and 7 not in N^-(14)!
#           - For x = 10: 15 in N^-_F[10] and 15 not in N^-(14)!
#           - For x = 12: 16 in N^-_F[12] and 16 not in N^-(14)!
#           - For x = 13: 17 in N^-_F[13] and 17 not in N^-(14)!
#           - For x in {15, 16, 17}: x itself not in N^-(14)!
#         - **ZERO RESIDUAL HALF-BLOCKERS IN F!!**
#         - **ZERO QKs DISJOINT FROM K!!**
#         - **ZERO STRONG P PAIRS!!**
#         - **STRONGLY CONNECTED (0 -> 15 -> 10 -> 14 -> 4,5,6 -> 0,1,2,3)!!**
#         - **AND 100% ESCAPES UPGRADED THEOREM 2.1'!!**

def build_D18_Escape_Up21():
    n, out = build_D14()
    for _ in range(4): out.append(set())
    n = 18
    # p = 14: 3-blocked by A={4,5,6}
    out[0].add(14)
    out[14].add(4); out[14].add(5); out[14].add(6)
    # 14 -> 7, and {8..13} -> 14
    out[14].add(7)
    for x in range(8, 14):
        out[x].add(14)
    # Clique T = {15, 16, 17} in P_0, non-adj to 14
    for t in [15, 16, 17]:
        out[0].add(t)
        for t2 in [15, 16, 17]:
            if t != t2: out[t].add(t2)
    out[15].add(10)
    out[16].add(12)
    out[17].add(13)
    #Wait: also make sure P_7 doesn't have a QK? P_7 is already in D14, wait: in B_1 = {1, a02},
    # does B_1 2-reach {15, 16, 17}? YES: a02 -> 0 -> {15, 16, 17}!!
    # Wait: what about {1, a02, 10}? Could 10 -> 14 cover 14 in B_1' = {1, a02, 10}?!
    # AHA!! CHECK IF {1, a02, 10} IS A LEAF QK! YES, because 10 is in F_1 = P_7 u {15,16,17}!
    # So check_upgraded_thm21 tries ALL leaf QKs B_j, INCLUDING {1, a02, 10} which COVERS 14!
    # WAIT A SECOND!!
    # If {1, a02, 10} IS a leaf QK that covers 14, then B_1' = {1, a02, 10}, B_2' = {2, a03}, B_3' = {3, a01}
    # DOES seal it via Upgraded Thm 2.1' UNLESS we check whether B_1' = {1, a02, 10} has 10 in B_1' and F_2 = P_7 u {15,16,17}!!
    # LET'S RUN IT AND SEE!!
    return n, out

n, out = build_D18_Escape_Up21()
qks = all_qks(n, out)
disj_k = [q for q in qks if (q & 0b1111) == 0]
sp = count_sp(n, out, qks)
std, up, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
print(f"D18_Escape_Up21: SC={is_sc(n,out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}, leaves={lcnt}")
print(f"  Std2.1={std}, Up2.1'={up}, det={det}")
