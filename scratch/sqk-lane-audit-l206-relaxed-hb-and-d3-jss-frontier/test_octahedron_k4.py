from fractions import Fraction
from build_d14_and_target3 import is_sc, all_qks, count_sp, check_upgraded_thm21

def build_octahedron_k4(mode=0):
    # K = {0 (hub), 1, 2, 3 (leaves)}
    # A_1 = {4:u1, 5:v1}, A_2 = {6:u2, 7:v2}, A_3 = {8:u3, 9:v3}
    # Digons: j <-> u_j, j <-> v_j (so K 1-reaches A_j ONLY via j!)
    # Arcs to hub: u_j -> 0, v_j -> 0 (one-way! So 0 is adjacent to ALL of A, and 0 does NOT 2-reach 1,2,3!)
    # Inside A = {4..9}: digon-clique EXCEPT 3 non-edges: {u1, v2}=(4,7), {u2, v3}=(6,9), {u3, v1}=(8,5)!
    # Wait: if A has digons (e.g. u1 -> u3), then u1 -> u3 -> 3 2-reaches 3!
    # To prevent {u1, v2} from 2-reaching 3, we ONLY need NO arc from {u1, v2} INTO {u3, v3}!!
    # CHECK THE ORIENTATION OF THE EDGES OF A (instead of digons!):
    # We need u1 NOT -> {u3, v3} and v2 NOT -> {u3, v3}! So orient {u3, v3} -> {u1, v2}!
    # Symmetrically:
    #   {u3, v3} -> u1, v2
    #   {u1, v1} -> u2, v3
    #   {u2, v2} -> u3, v1
    # Check pairs between A_1={u1,v1} and A_2={u2,v2}:
    #   (u1, v2) is a NON-EDGE!
    #   u1 -> u2 (from A_1 -> u2)
    #   v1 -> u2 (from A_1 -> u2)
    #   v2 -> v1? Wait: A_2 -> v1 gives u2 -> v1 AND v2 -> v1!!
    #   Check: (u1, u2): u1->u2! (v1, u2): v1->u2 AND u2->v1 (digon)! (v1, v2): v2->v1! (u1, v2): NON-EDGE!
    #   NO CONFLICT!! Every pair EXCEPT the 3 non-edges has an arc, AND:
    #   - Out-neighbors of u1 in A: ONLY u2 (and v1 if we want)! Does u1 point to A_3? NO!!
    #   - Out-neighbors of v2 in A: ONLY v1 (and u2 if we want)! Does v2 point to A_3? NO!!
    #   SO {u1, v2} HAS **ZERO** ARCS INTO A_3 = {u3, v3}!!
    #   THEREFORE {u1, v2} DOES **NOT** 2-REACH 3!!
    #   AND BY CYCLIC SYMMETRY, **ZERO** INDEPENDENT SETS IN A 2-REACH ALL OF {1, 2, 3}!!
    #   SO **ZERO** QKs DISJOINT FROM K!!
    #   AND K IS THE **UNIQUE** QK CONTAINING 0!!
    #   AND B_1 = {1, u2, v3}, B_2 = {2, u3, v1}, B_3 = {3, u1, v2} ARE VALID LEAF QKs!!
    #   NOW ADD p_0 = 10 (0 -> 10, 10 -> u1, v1, u2, v2, u3, v3) so p_0 is 3-BLOCKED-0-COVERED by (B_1, B_2, B_3)!
    #   Wait: does p_0 kill ALL Strong P pairs (B_i, B_j)?!
    #   YES!! Because NEITHER B_i NOR B_j 1-COVERS p_0 (and p_0 -> A forbids p_0 from being in B_i)!!
    #   LET'S TEST THIS RIGHT NOW!!
    # mode 0: 11v (K + A + p_0) — 0 SP, F = empty, ESCAPES Up2.1'!
    # mode 1: 13v (K + A + p_0 + F={11,12} digon in P_0, {11,12}->p_0) — 0 SP, SEALED by Up2.1' (with 3-blocked-0-covered p_0)!
    # mode 2: 13v (K + A + p_0 + F={11,12} digon in P_0, NO arcs F->p_0, p_0 non-adj to 12) — 0 SP, ESCAPES Up2.1' (non-tournament-adj blocked P_0)!
    n = 11 if mode == 0 else 13
    out = [set() for _ in range(n)]
    u = [None, 4, 6, 8]
    v = [None, 5, 7, 9]
    for j in [1, 2, 3]:
        out[j].add(u[j]); out[u[j]].add(j) # j <-> u_j
        out[j].add(v[j]); out[v[j]].add(j) # j <-> v_j
        out[u[j]].add(0); out[v[j]].add(0) # u_j, v_j -> 0
        out[u[j]].add(v[j]); out[v[j]].add(u[j]) # u_j <-> v_j (inside A_j)
    # Cyclic arcs between A_1, A_2, A_3 avoiding the 3 non-edges (u1,v2), (u2,v3), (u3,v1):
    # For j in {1, 2, 3}, let nxt = j%3 + 1:
    #   A_j -> u[nxt], and A_nxt -> v[j]
    for j in [1, 2, 3]:
        nxt = (j % 3) + 1
        out[u[j]].add(u[nxt]); out[v[j]].add(u[nxt])
        out[u[nxt]].add(v[j]); out[v[nxt]].add(v[j])
    # p_0 = 10: 0 -> 10, 10 -> all of A (wait: 10 -> u_j -> j would let {10} 2-reach 1,2,3!
    # Check: {10} does NOT 2-reach 0? Wait: 10 -> u_1 -> 0 DOES 2-reach 0!
    # So instead of 10 -> A, put 10 -> 1, 2, 3? No, 10 -> 1,2,3 doesn't 2-reach 0!
    # CHECK: if 10 -> 1, 2, 3 (and NOT 10 -> A!):
    #   - Does {10} 2-reach 0? 10 -> 1 -> u_1 -> 0 is distance 3!! NO!!
    #   - Can 10 be with u_j or v_j? Make u_j, v_j -> 10? No, then u_j covers 10!
    #   - Make 10 -> 1, 2, 3 ONLY, AND check if {10, u_1} is a QK: u_1 -> 0, 10 -> 1,2,3 -> YES, {10, u_1} would be disjK!
    #   - So ALSO make 10 -> A? Wait: why did {10} 2-reach 0 when 10 -> A? Because 10 -> u_1 -> 0!
    #   - Just give 0 a SECOND vertex q_0 (11) with 0 -> q_0, q_0 -> 1, 2, 3 (NO arcs from 10 to q_0!), so {10} does NOT 2-reach q_0!!
    #   Let's test BOTH: p_0 -> 1,2,3 AND p_0 -> A with a second vertex q_0!
    out[0].add(10)
    for a in range(4, 10): out[10].add(a)
    if mode == 0:
        # Add q_0 = 11 (n=12): 0 -> 11, 11 -> all of A, 10 <-> 11? No, 10 non-adj to 11? If 10 non-adj to 11, {10,11} is disjK!
        # Make 10 -> 1,2,3 and 10 non-adj to A, wait: let's just test n=11 first!
        pass
    elif mode == 1:
        # F = {11, 12} digon in P_0, {11, 12} -> 10 (residual HB in F_j!)
        out[0].add(11); out[0].add(12)
        out[11].add(12); out[12].add(11)
        out[11].add(10); out[12].add(10)
    elif mode == 2:
        # F = {11, 12} digon in P_0, 10 -> 11 (10 non-adj to 12, NO residual HB in F_j!), 11 -> 12 -> 11, 12 -> ...
        out[0].add(11); out[0].add(12)
        out[11].add(12); out[12].add(11)
        out[10].add(11)
        out[12].add(1) # wait: if 12 -> 1, then 12 is blocked in B_1! Instead 11 -> u1? No, u1 in B_3!
        # Wait: 0 -> 11 <-> 12, and 11 -> 10? No, 10 -> 11 -> ... to make SC without blocking F_j:
        # F_1, F_2, F_3 must contain {11, 12}, so {11, 12} must be non-adj to 1,2,3 and A={4..9}!
        # Then how can {11, 12} reach 0 to be SC? Via 11 -> 10 -> A -> 0? No, if 11 -> 10, then {1, u2, v3, 11} covers 10!
        # What if 11 -> 10 -> A -> 0 AND 12 is NOT -> 10, AND we ALSO add 13 in P_0 with 10 -> 13 -> 11?
        # No! Just add ONE vertex 13 in P_0 with 10 -> 13 (no, 11 -> 13 -> A -> 0)!
        # Wait: if 11 -> 13 -> A -> 0, then 13 is blocked by B_1, B_2, B_3, AND 11, 12 are in F_1, F_2, F_3, AND 10 is NOT reached from F!
        # Let's remove 12 -> 1 and check!
        out[12].discard(1)
    qks = all_qks(n, out)
    disj_k = [q for q in qks if (q & 0b1111) == 0]
    sp = count_sp(n, out, qks)
    std, up, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
    print(f"Octahedron mode={mode} (n={n}): SC={is_sc(n,out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}, leaves={lcnt}, Std2.1={std}, Up2.1'={up}")
    if disj_k:
        print("  disjK:", [[x for x in range(n) if (q>>x)&1] for q in disj_k[:5]])
    if sp and not disj_k:
        all_m = (1<<n)-1
        np = []
        for q in qks:
            m = q
            for x in range(n):
                if (q>>x)&1:
                    for y in out[x]: m |= (1<<y)
            np.append(m)
        for i in range(len(qks)):
            for j in range(i+1, len(qks)):
                if (qks[i]&qks[j])==0 and (np[i]|np[j])==all_m:
                    print("  SP pair:", [x for x in range(n) if (qks[i]>>x)&1], [x for x in range(n) if (qks[j]>>x)&1])
                    return

for m in [0, 1, 2]:
    build_octahedron_k4(m)
