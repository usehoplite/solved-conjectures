from fractions import Fraction
from build_d14_and_target3 import is_sc, all_qks, count_sp, check_upgraded_thm21

def build_oct_d14(p0_block_mode="none", add_F_mode="none"):
    # K = {0, 1, 2, 3}
    # A = {4:u1, 5:v1, 6:u2, 7:v2, 8:u3, 9:v3}
    # P = {10:p0, 11:p1, 12:p2, 13:p3}
    # Optional F = {14, 15} (digon in P_0)
    n = 14 if add_F_mode == "none" else 16
    out = [set() for _ in range(n)]
    u = [None, 4, 6, 8]
    v = [None, 5, 7, 9]
    for j in [1, 2, 3]:
        out[j].add(u[j]); out[u[j]].add(j) # j <-> u_j
        out[j].add(v[j]); out[v[j]].add(j) # j <-> v_j
        out[u[j]].add(0); out[v[j]].add(0) # u_j, v_j -> 0
        out[u[j]].add(v[j]); out[v[j]].add(u[j]) # u_j <-> v_j
    for j in [1, 2, 3]:
        nxt = (j % 3) + 1
        out[u[j]].add(u[nxt]); out[v[j]].add(u[nxt])
        out[u[nxt]].add(v[j]); out[v[nxt]].add(v[j])
    for i in range(4):
        out[i].add(10 + i) # i -> p_i
    if p0_block_mode == "p0_to_A":
        for a in range(4, 10): out[10].add(a)
    elif p0_block_mode == "p0_to_leaves":
        out[10].add(1); out[10].add(2); out[10].add(3)
    elif p0_block_mode == "all_p_to_A_and_SC":
        # p_0 -> A, p_j -> u_j, v_j (so p_j is NOT in F_i? Wait: p_j -> u_j, v_j makes D SC!)
        for a in range(4, 10): out[10].add(a)
        for j in [1, 2, 3]:
            out[10 + j].add(u[j]); out[10 + j].add(v[j])
    elif p0_block_mode == "p0_to_A_pj_to_0":
        for a in range(4, 10): out[10].add(a)
        for j in [1, 2, 3]: out[10 + j].add(0)
    elif p0_block_mode == "p0_to_123_pj_to_0":
        out[10].add(1); out[10].add(2); out[10].add(3)
        for j in [1, 2, 3]: out[10 + j].add(0)

    if add_F_mode == "sealed":
        out[0].add(14); out[0].add(15)
        out[14].add(15); out[15].add(14)
        out[14].add(10); out[15].add(10)
    elif add_F_mode == "escape_nonadj":
        out[0].add(14); out[0].add(15)
        out[14].add(15); out[15].add(14)
        out[10].add(14) # p_0 -> 14, non-adj to 15, NO arc from F to p_0!
        # SC arc from F: 14 -> 11 (p_1 -> 0 -> 14)! Still F={14,15} is non-adj to B_1,B_2,B_3!
        out[14].add(11)
    return n, out

for pmode in ["none", "p0_to_A", "p0_to_leaves", "all_p_to_A_and_SC", "p0_to_A_pj_to_0", "p0_to_123_pj_to_0"]:
    for fmode in ["none", "sealed", "escape_nonadj"]:
        n, out = build_oct_d14(pmode, fmode)
        qks = all_qks(n, out)
        disj_k = [q for q in qks if (q & 0b1111) == 0]
        sp = count_sp(n, out, qks)
        if sp == 0:
            std, up, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
            print(f"0-SP!! pmode={pmode} fmode={fmode} (n={n}): SC={is_sc(n,out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}, leaves={lcnt}, Std2.1={std}, Up2.1'={up}, det={det}")
        else:
            print(f"       pmode={pmode} fmode={fmode} (n={n}): SC={is_sc(n,out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}")
