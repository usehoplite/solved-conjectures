from fractions import Fraction
from build_d14_and_target3 import is_sc, all_qks, count_sp, check_upgraded_thm21

# Exact K_{1,3} Overlap Star construction!
# K = {0 (hub), 1, 2, 3 (leaves)}
# X = {4:x_1, 5:x_2, 6:x_3} where x_j -> 0 and x_j -> j, and i -> x_j for i in {1,2,3}\{j}!
# Also give hub 0 a private out-neighbor p_0 = 7 (0 -> 7, and 7 -> ...)!
# Wait: if we also want 0 disjK (no QK disjoint from K):
# In X = {4, 5, 6}: if X is a 3-clique (or 3-cycle), can {x_1} alone 2-reach all of K?
# Check: x_1 -> 0, 1; if x_1 -> x_2 -> 2 and x_1 -> x_3 -> 3, then {x_1} WOULD 2-reach all of K!
# So make X an INDEPENDENT set? No, then {x_1, x_2, x_3} IS a QK disjoint from K!
# Make X a 3-cycle 4->5->6->4: then x_1 -> x_2 -> 2 (2-reaches 2), misses 3 (dist(x_1, 3) = 3: 4->5->6->3)!!
# AND {x_1} is a maximal IS in X (alpha(C_3) = 1)!
# SO ZERO QKs DISJOINT FROM K!!
# LET'S TEST THIS 8-VERTEX / 11-VERTEX / 15-VERTEX DIGRAPH RIGHT NOW!!

def test_star():
    # 8v: K={0,1,2,3}, X={4,5,6} (C_3: 4->5->6->4), p_0 = 7 (0->7, 7->4,5,6? or 7->1,2,3?)
    for p0_out in [[1,2,3], [4,5,6], [1,2,3,4,5,6]]:
        n = 8
        out = [set() for _ in range(n)]
        for j in range(1, 4):
            x = 3 + j
            out[x].add(0); out[x].add(j) # x_j -> 0, j
            for i in range(1, 4):
                if i != j: out[i].add(x) # leaf i -> x_j
        # C_3 on X: 4->5->6->4
        out[4].add(5); out[5].add(6); out[6].add(4)
        # p_0 = 7: 0 -> 7
        out[0].add(7)
        for v in p0_out: out[7].add(v)
        qks = all_qks(n, out)
        disj_k = [q for q in qks if (q & 0b1111) == 0]
        sp = count_sp(n, out, qks)
        std, up, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
        print(f"8v Star p0->{p0_out}: SC={is_sc(n,out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}, leaves={lcnt}, Std2.1={std}, Up2.1'={up}")

    # Wait: in 8v above, if p0 -> [4,5,6], check if {1} alone 2-reaches p_0 (7):
    # 1 -> x_2 -> 0 -> 7 is dist 3!! So {1} does NOT 2-reach 7!
    # To let leaf B_1 2-reach 7 (p_0), add a vertex y_j for each leaf (or let {1, a_0} be B_1, where a_0 -> 0 -> 7!!)!
    # YES!! In Quarter-Kernel + 3-Leaf, B_j = {k_j, y_j} where y_j -> 0 (so y_j -> 0 -> p_0 2-reaches p_0!!)!
    # Wait: we need y_j to be NON-ADJACENT to k_j, AND y_j -> 0, AND y_j NOT -> k_i (otherwise y_j is x_i)!
    # So put Y = {y_1, y_2, y_3} (3 vertices, dominated by K, with y_j -> 0, non-adj to k_j)!
    # Specifically, for each j in {1, 2, 3}:
    #   - y_j -> 0 (so y_j in A_0!),
    #   - k_i -> y_j for i in {1, 2, 3} \ {j} (so y_j is NON-ADJACENT to k_j, and K 1-reaches y_j!),
    #   - Put C_3 (or clique) on Y u X so NO QK disjoint from K exists!
    #   - Wait: if p_0 -> y_1, y_2, y_3 (3-blocked by B_1={1,y_1}, B_2={2,y_2}, B_3={3,y_3}!!):
    #     CHECK THAT!!
    #     In B_1 = {1, y_1}: 1 -> x_2 -> 2, 1 -> x_3 -> 3, y_1 -> 0 -> p_0!!
    #     SO B_1 = {1, y_1} 2-REACHES ALL OF V(D)!!
    #     AND p_0 -> y_1, y_2, y_3 means p_0 IS **3-BLOCKED-0-COVERED** BY (B_1, B_2, B_3)!!
    #     LET'S TEST THIS 11v / 14v / 15v GRAPH RIGHT NOW!!
    for name, add_F in [("11v_Star_3blocked_noF", 0), ("13v_Star_3blocked_sealed_Up21", 1), ("13v_Star_3blocked_ESCAPES_Up21", 2)]:
        n = 11 if add_F == 0 else 13
        out = [set() for _ in range(n)]
        # K = {0, 1, 2, 3}, X = {4, 5, 6}, Y = {7, 8, 9}, p_0 = 10
        for j in range(1, 4):
            x = 3 + j; y = 6 + j
            out[x].add(0); out[x].add(j) # x_j -> 0, j
            out[y].add(0)                # y_j -> 0
            for i in range(1, 4):
                if i != j:
                    out[i].add(x) # leaf i -> x_j
                    out[i].add(y) # leaf i -> y_j
        # C_3 on X: 4->5->6->4
        out[4].add(5); out[5].add(6); out[6].add(4)
        # Digon-clique on Y: 7<->8<->9<->7
        for u in [7,8,9]:
            for v in [7,8,9]:
                if u != v: out[u].add(v)
        # Make Y and X completely adjacent (specifically x_j -> y_i so y_i doesn't 2-reach leaves via X!)
        for x in [4,5,6]:
            for y in [7,8,9]:
                out[x].add(y)
        # p_0 = 10: 0 -> 10, 10 -> y_1, y_2, y_3 (3-blocked by B_1, B_2, B_3!)
        out[0].add(10)
        out[10].add(7); out[10].add(8); out[10].add(9)
        # Also 10 -> x_1, x_2, x_3? No, if 10 -> x_1 then 10 -> x_1 -> 1 (2-reaches 1). Keep 10 -> 7,8,9 ONLY!
        if add_F >= 1:
            # F = {11, 12} digon in P_0 (0 -> 11, 12; non-adj to 1,2,3 and Y={7,8,9})
            out[0].add(11); out[0].add(12)
            out[11].add(12); out[12].add(11)
            if add_F == 1:
                # Sealed by Upgraded Thm 2.1': {11, 12} -> 10 (residual HB in F_j!)
                out[11].add(10); out[12].add(10)
            else:
                # Escapes Upgraded Thm 2.1': NO arcs from F to 10! Just 11 -> 4? Wait: 11 -> 4 would make 11 adjacent to x_1.
                # Better: 11 -> 0? No, then 11 in A_0! Just 11 -> 10 (ONLY 11 -> 10, NOT 12 -> 10!!):
                # Wait: if 11 -> 10, then {1, 7, 11} is a leaf QK that COVERS 10!
                # So DON'T put 11 -> 10! Put 10 -> 11 (p_0 -> 11, non-adjacent to 12!!), and 11 -> 7 (SC! Wait: 11 -> 7 makes 11 blocked in B_1, not in F_1! Instead 11 -> 4 (x_1) so 11 is in F_1, F_2, F_3!)
                out[10].add(11)
                out[11].add(4) # 11 -> x_1 (not in B_1, B_2, B_3! So F_j = {11, 12}!)
        qks = all_qks(n, out)
        disj_k = [q for q in qks if (q & 0b1111) == 0]
        sp = count_sp(n, out, qks)
        std, up, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
        print(f"{name}: SC={is_sc(n,out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}, leaves={lcnt}, Std2.1={std}, Up2.1'={up}, det={det}")

def inspect_14v_star():
    n = 14
    out = [set() for _ in range(n)]
    for j in range(1, 4):
        x = 3 + j; y = 6 + j; p = 10 + j
        out[x].add(0); out[x].add(j); out[y].add(0); out[j].add(p); out[x].add(p); out[p].add(y)
        for i in range(1, 4):
            if i != j: out[i].add(x); out[i].add(y)
    out[4].add(5); out[5].add(6); out[6].add(4)
    for u in [7,8,9]:
        for v in [7,8,9]:
            if u != v: out[u].add(v)
    for x in [4,5,6]:
        for y in [7,8,9]: out[x].add(y)
    out[0].add(10); out[10].add(7); out[10].add(8); out[10].add(9)
    qks = all_qks(n, out)
    all_m = (1<<n)-1
    np = []
    for q in qks:
        m = q
        for u in range(n):
            if (q >> u) & 1:
                for v in out[u]: m |= (1 << v)
        np.append(m)
    print("First 10 SP pairs of 14v star:")
    shown = 0
    for i in range(len(qks)):
        for j in range(i+1, len(qks)):
            if (qks[i]&qks[j])==0 and (np[i]|np[j])==all_m:
                print(" ", [v for v in range(n) if (qks[i]>>v)&1], [v for v in range(n) if (qks[j]>>v)&1])
                shown += 1
                if shown >= 10: break
        if shown >= 10: break

inspect_14v_star()
