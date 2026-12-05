from fractions import Fraction
from build_d14_and_target3 import is_sc, all_qks, count_sp, check_upgraded_thm21

def build_D14():
    # K = {0 (hub), 1, 2, 3 (leaves)}
    # C3 = {4:a01, 5:a02, 6:a03}: a_{0j} -> 0, j; digon j <-> a_{0j} (or k_i -> a_{0j} for i in {1,2,3}\{j}!)
    # Wait: let's check both k_i -> a_{0j} (i != j) with C_3: 4->5->6->4!
    # P_7 = {7..13}: 0 -> P_7, Paley tournament on P_7: x -> y iff (y-x)%7 in {1,2,4}
    n = 14
    out = [set() for _ in range(n)]
    for j in [1, 2, 3]:
        a = 3 + j
        out[a].add(0); out[a].add(j) # a_{0j} -> 0, j
        out[j].add(a)                # digon j <-> a_{0j} (so K 1-reaches a_{0j}, and i in {1,2,3}\{j} is non-adj to a_{0j}!)
    # C_3 on {4, 5, 6}: 4->5->6->4
    out[4].add(5); out[5].add(6); out[6].add(4)
    # P_7 on {7..13}:
    for x in range(7):
        out[0].add(7 + x)
        for d in [1, 2, 4]:
            out[7 + x].add(7 + (x + d) % 7)
    return n, out

def build_D15_3blocked():
    # D14 + p=14 in P_0, SC, 3-blocked-0-covered by A={4,5,6}, tournament-adj to P_7 with residual HB!
    n, out = build_D14()
    out.append(set())
    n = 15
    out[0].add(14) # 0 -> 14 (in P_0)
    out[14].add(4); out[14].add(5); out[14].add(6) # 14 -> a01, a02, a03 (3-blocked!)
    # All of P_7 -> 14 (so every x in P_7 is a residual HB for 14! Also makes D15 SC: 0->P7->14->A->0,j!)
    for x in range(7, 14):
        out[x].add(14)
    return n, out

def build_D15_Escape_Up21(mode=0):
    # Target 3 candidate: D14 + p=14 in P_0 that ESCAPES Upgraded Thm 2.1'!
    # 0 -> 14, 14 -> 1, 2, 3 (3-blocked by k_1 in B_1, k_2 in B_2, k_3 in B_3!!),
    # AND 14 has NO single-vertex residual HB in P_7 (e.g. non-adjacent to P_7, or only 1 in-neighbor in P_7)!
    n, out = build_D14()
    out.append(set())
    n = 15
    out[0].add(14)
    out[14].add(1); out[14].add(2); out[14].add(3)
    if mode == 0:
        # Non-SC (P_7 has no out-arcs to 14 or A), 14 completely non-adj to P_7
        pass
    elif mode == 1:
        # SC! Give 7 -> 14 ONLY (1 in-neighbor in P_7, non-adj to 8..13!).
        # Since N^-_{P_7}[x] has size 4 for every x in P_7, NO x has N^-_{P_7}[x] <= {0, 7}!
        # And D15 is SC (0 -> P_7 -> 7 -> 14 -> 1,2,3 -> A -> 0)!
        out[7].add(14)
    elif mode == 2:
        # SC! Give 14 -> 7, 8, 9 (no, 7 -> 14 and 8 -> 14: 2 in-neighbors, still < 4 so NO residual HB!)
        # Wait: if 7 -> 14, could {1, a02, 7} be a leaf QK that COVERS 14?!
        # YES!! CHECK THAT!! If 7 -> 14, then B_1' = {1, a02, 7} IS a leaf QK that 1-COVERS 14!!
        # SO TO PREVENT ANY B_j FROM COVERING 14, 14 MUST HAVE **ZERO** IN-NEIGHBORS IN P_7!!
        # Instead, make P_7 reach K via 7 -> 1 (no, 7 -> 1 blocks 7 in B_1) -> make 14 non-adj to P_7,
        # and make P_7 -> 14? NO! Make 14 -> 7 (out-arc from 14 to P_7) — wait: if 14 -> 7, P_7 still has no out-arc.
        # How to make D SC with ZERO in-neighbors of 14 in P_7?
        # Put 7 -> 1? No, just check mode=0 and mode=1 first!
        out[7].add(14); out[8].add(14)
    return n, out

for name, fn in [
    ("D14", build_D14),
    ("D15_3blocked", build_D15_3blocked),
    ("D15_Escape_m0 (0 in P7)", lambda: build_D15_Escape_Up21(0)),
    ("D15_Escape_m1 (1 in P7, SC)", lambda: build_D15_Escape_Up21(1)),
    ("D15_Escape_m2 (2 in P7, SC)", lambda: build_D15_Escape_Up21(2)),
]:
    n, out = fn()
    qks = all_qks(n, out)
    disj_k = [q for q in qks if (q & 0b1111) == 0]
    sp = count_sp(n, out, qks)
    std, up, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
    print(f"{name:28s}: SC={str(is_sc(n,out)):5s} QKs={len(qks):3d} disjK={len(disj_k):2d} SP={sp:3d} leaves={lcnt} Std2.1={std} Up2.1'={up}")
