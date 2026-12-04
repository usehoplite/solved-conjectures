from fractions import Fraction
from test_c4_knockout import (
    n35, adj35, w35, c4, supp_u, q_idx, n65, adj65, w65, Q0_mask, all35, all65,
    in_mask, npp_mask, np_set, npp_set_in_sub, all_indep_sets_in_sub,
    all_qks_in_sub_alpha2, weight_of_mask, true_Q
)

# Make D68 strongly connected and sink-free by adding TWO buffer vertices r1=68, r2=69:
# - Every q_u in Q0 has arc q_u -> r1 (so Q0 is sink-free!)
# - r1 -> r2 -> 0 (so Q0 reaches U in 3 steps, NOT 2 steps! Distance from q_u to 0 is 3!)
# - Every u in U has arc u -> r2? Wait: if u -> r2, then r2 is 1-dominated by U, and r1 is 2-dominated by U (via u -> q_u -> r1)!
#   Check! Does u -> r2 let r2 help anything? No, r2 only goes to 0 (weight 0).
#   Wait: if u -> r1? No, if u -> r1 then r1 -> r2 -> 0 is fine, and r1 is in N^+(U)!
#   Wait: we don't want r1 in N^+(U) to conflict with Q0, and we want r1, r2 to be in U_ext = U U {r1, r2}!
#   Let's check: with r1 -> r2 -> 0, and u -> r2 for all u in U, and q_u -> r1 for all q_u in Q0:
#   - Every u in U reaches q_u (if u in supp_u) -> r1 -> r2 -> 0 -> ... -> everything in U!
#   - Since U = T32[12 <- C4] is strongly connected, EVERY vertex in U U Q0 U {r1, r2} reaches EVERY other vertex!
#   - Is it ORIENTED? Check: no digons (r1 only has in-arcs from Q0 and out-arc to r2; r2 only has in-arcs from U and r1, and out-arc to 0?
#     WAIT: 0 in U has 0 -> r2 AND r2 -> 0 would be a digon! So add u -> r2 for all u in U \ {0}!)
#   - Is it SOURCE-FREE and SINK-FREE?
#     - U: every u in U has in-neighbors in U and out-neighbors in U.
#     - Q0: every q_u has in-neighbor u and out-neighbor r1.
#     - r1: in-neighbors Q0, out-neighbor r2.
#     - r2: in-neighbors (U \ {0}) U {r1}, out-neighbor 0.
#   - What is w(r1), w(r2)? Zero! (w is supported ONLY on Q0, same exact w65!)
#   - Does r1 or r2 help Direct-2Step-U or A5-pruned reach C4?! Let's check!

n70 = n65 + 2
r1, r2 = n65, n65 + 1
adj70 = adj65[:] + [0, 0]
for u in supp_u:
    adj70[q_idx[u]] |= (1 << r1)
adj70[r1] |= (1 << r2)
adj70[r2] |= (1 << 0)
for u in range(1, n35):
    adj70[u] |= (1 << r2)

all70 = (1 << n70) - 1
U70_mask = all35 | (1 << r1) | (1 << r2)
w70 = w65[:] + [Fraction(0), Fraction(0)]

# Verify oriented, source-free, sink-free, strongly connected!
for u in range(n70):
    assert ((adj70[u] >> u) & 1) == 0
    assert adj70[u] != 0, f"Sink {u}"
    assert in_mask(adj70, u) != 0, f"Source {u}"
    for v in range(u + 1, n70):
        assert not (((adj70[u] >> v) & 1) and ((adj70[v] >> u) & 1)), f"Digon {u},{v}"

def reachable(adj, start):
    vis = 1 << start
    q = [start]
    while q:
        u = q.pop()
        nb = adj[u] & ~vis
        while nb:
            lsb = nb & -nb
            v = lsb.bit_length() - 1
            vis |= lsb
            q.append(v)
            nb ^= lsb
    return vis

rev70 = [0] * n70
for u in range(n70):
    for v in range(n70):
        if (adj70[u] >> v) & 1:
            rev70[v] |= (1 << u)
assert reachable(adj70, 0) == all70
assert reachable(rev70, 0) == all70
print(f"D70_SC (n={n70}): verified ORIENTED, SOURCE-FREE, SINK-FREE, STRONGLY CONNECTED!")

# Check Direct-2Step-U(D70_SC) for every u in U70 = U U {r1, r2}!
# Wait: let's check what happens for u in C4:
#   N^{++}[12] contains all of U \ {34}, plus r2 (since 12 -> r2), plus r1 (since 12 -> q_12 -> r1!), plus q_v for v in N^+[12]!
#   So H_12 = D70_SC - N^{++}[12] consists of {34} U {q_v : v in N^-(12) cap supp_u}!
#   In H_12, 34 has NO in-neighbors (all its in-neighbors are 33 and N^-(12), wait: N^-(12) is deleted! 33 is deleted! q_v only goes to r1 which is deleted!).
#   So 34 is ISOLATED in H_12, hence MUST be in every QK of H_12, and 34 -> 12 blocks Direct-2Step-U on 12!!
# What about u = r1 or u = r2?
#   N^{++}[r1] = {r1, r2, 0}. H_{r1} contains ALL of Q0, and every q_u -> r1!
#   Wait: can a QK of H_{r1} avoid Q0? ONLY if FU 2-dominates ALL of Q0, which requires N^+[FU] to contain ALL of supp_u (size 33)!
#   No IS of size <= 2 in T32[12 <- C4] has N^+[FU] containing all 33 vertices of supp_u (max is 149/221 < 1)!
#   So EVERY QK of H_{r1} contains some q_u -> r1, blocking r1!!
#   What about u = r2? N^{++}[r2] = {r2, 0} U N^+(0). H_{r2} contains N^-(0) in U, and EVERY v in N^-(0) has v -> r2,
#   Wait: if a QK of H_{r2} has FU in N^-(0), it hits r2 (since every v != 0 in U has v -> r2)!
#   So r2 is ALSO blocked!!
# Let's verify this AND check A5-pruned (with FULL D-pruning) on D70_SC!

def all_indep_sets_U70(mask):
    # U70 = U35 U {r1, r2}. Note r2 is adjacent to ALL of U35 (0 via r2->0, others via u->r2) and to r1 (r1->r2)!
    # So r2 is ONLY in singleton {r2}!
    # r1 is non-adjacent to ALL of U35, so IS in U70 are:
    #   - {r2} (if r2 in mask)
    #   - {r1} (if r1 in mask)
    #   - S (any IS in U35 & mask)
    #   - S | {r1} (if r1 in mask and S is any IS in U35 & mask)
    res = []
    if (mask >> r2) & 1:
        res.append(1 << r2)
    u35_sub = mask & all35
    is35 = all_indep_sets_in_sub(adj35, u35_sub)
    res.extend(is35)
    if (mask >> r1) & 1:
        res.append(1 << r1)
        for S in is35:
            res.append(S | (1 << r1))
    return res

def all_qks_in_d70_sub(sub_mask):
    # Exact enumeration of ALL QKs of H = D70_SC[sub_mask]!
    # Any QK F = FU U FQ where FU is an IS in U70 & sub_mask (or empty) and FQ subseteq Q0 & sub_mask.
    # Constraints:
    #   - If r1 in FU, then FQ = empty (since every q_u -> r1!).
    #   - For any u in FU & all35, q_u not in FQ (since u -> q_u).
    #   - Since Q0 vertices ONLY have out-arc to r1, a q_u in sub_mask can ONLY be 2-dominated by:
    #     itself (q_u in FQ), OR u in N^+_H[FU] (so FU reaches q_u in <=2 steps: FU -> u -> q_u or u in FU -> q_u).
    #     Wait: can r2 -> 0 -> q_0? 0 not in supp_u! So NO other path reaches q_u!
    #   - Therefore, FQ is UNIQUELY determined by FU:
    #     FQ = { q_u in Q_sub : u not in N^+_H[FU] }!
    #   - Wait: what if FQ is empty, and r1 is in sub_mask? Then FU must 2-dominate r1 (either r1 in FU, or some u in FU has q_u in Q_sub so u -> q_u -> r1!).
    #   - What if FQ is nonempty? Then r1 cannot be in FU (since q_u -> r1), and FQ 2-dominates r1 (dist 1) and r2 (dist 2, if r1 in sub_mask!).
    U_sub = sub_mask & U70_mask
    Q_sub = sub_mask & Q0_mask
    res = []
    for FU in [0] + all_indep_sets_U70(U_sub):
        # Compute N^+_H[FU] restricted to U35 & sub_mask
        np_FU = np_set(adj70, FU) & sub_mask
        FQ = 0
        tmp = Q_sub
        while tmp:
            lsb = tmp & -tmp
            q = lsb.bit_length() - 1
            u = supp_u[q - n35]
            if not ((np_FU >> u) & 1):
                FQ |= (1 << q)
            tmp ^= lsb
        if FQ != 0 and ((FU >> r1) & 1):
            continue
        F = FU | FQ
        if F == 0:
            continue
        if npp_set_in_sub(adj70, F, sub_mask) == sub_mask:
            res.append(F)
    return res

def is_valid_qk_d70(F_mask):
    verts = [v for v in range(n70) if (F_mask >> v) & 1]
    for i, u in enumerate(verts):
        for v in verts[i+1:]:
            if ((adj70[u] >> v) & 1) or ((adj70[v] >> u) & 1):
                return False
    return npp_set_in_sub(adj70, F_mask, all70) == all70

def d_prune_d70(F_mask):
    # Exact D-pruning of F_mask in D70_SC
    FU = F_mask & U70_mask
    FQ = F_mask & Q0_mask
    fu_verts = [v for v in range(n70) if (FU >> v) & 1]
    pruned = []
    for mask_bits in range(0, 1 << len(fu_verts)):
        sub_fu = 0
        for i, v in enumerate(fu_verts):
            if (mask_bits >> i) & 1:
                sub_fu |= (1 << v)
        np_fu = np_set(adj70, sub_fu)
        req_q = 0
        for u in supp_u:
            if not ((np_fu >> u) & 1):
                req_q |= (1 << q_idx[u])
        if (req_q & FQ) != req_q:
            continue
        cand = sub_fu | req_q
        if cand != 0 and is_valid_qk_d70(cand):
            pruned.append(cand)
    return pruned

# Test Direct-2Step-U on D70_SC
d2su_70 = set()
for u in list(range(n35)) + [r1, r2]:
    sub = all70 & ~npp_mask(adj70, u)
    in_u = in_mask(adj70, u)
    for qp in all_qks_in_d70_sub(sub):
        if (qp & in_u) == 0:
            F = qp | (1 << u)
            assert is_valid_qk_d70(F)
            for fp in d_prune_d70(F):
                d2su_70.add(fp)

# Test A5-pruned (ALL IS S <= U70, FULL D-pruning) on D70_SC
a5p_70 = set()
for S in all_indep_sets_U70(U70_mask):
    sub = all70 & ~np_set(adj70, S)
    for qp in all_qks_in_d70_sub(sub):
        out_qp = 0
        tmp = qp
        while tmp:
            lsb = tmp & -tmp
            x = lsb.bit_length() - 1
            out_qp |= adj70[x]
            tmp ^= lsb
        F = qp | (S & ~out_qp)
        assert is_valid_qk_d70(F)
        for fp in d_prune_d70(F):
            a5p_70.add(fp)

best_d2su = min(weight_of_mask(w70, Q & Q0_mask) for Q in d2su_70)
best_a5p = min(weight_of_mask(w70, Q & Q0_mask) for Q in a5p_70)
print(f"D70_SC Direct-2Step-U (D-pruned): count={len(d2su_70)}, min = {best_d2su} ({float(best_d2su):.6f})")
print(f"D70_SC A5-pruned (ALL IS S<=U70, FULL D-pruning): count={len(a5p_70)}, min = {best_a5p} ({float(best_a5p):.6f})")
print(f"D70_SC UNION min = {min(best_d2su, best_a5p)} > 1/2? {min(best_d2su, best_a5p) > Fraction(1, 2)}")

# True QK {12, 33} U req_Q
np_t = np_set(adj70, true_Q)
req_t = 0
for u in supp_u:
    if not ((np_t >> u) & 1):
        req_t |= (1 << q_idx[u])
true_F = true_Q | req_t
assert is_valid_qk_d70(true_F)
print(f"D70_SC True QK weight = {weight_of_mask(w70, true_F & Q0_mask)} ({float(weight_of_mask(w70, true_F & Q0_mask)):.6f}) < 1/2!")
