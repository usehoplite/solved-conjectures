from fractions import Fraction
from test_c4_knockout import (
    n35, adj35, w35, c4, supp_u, q_idx, n65, adj65, w65, Q0_mask, all35, all65,
    in_mask, npp_mask, np_set, npp_set_in_sub, all_indep_sets_in_sub,
    all_qks_in_sub_alpha2, weight_of_mask, true_Q
)

# 1. Check D68_SC: add back-arcs q_u -> 0 for ALL u in supp_u!
# Wait: 0 is NOT in supp_u (w35[0] == 0), and 0 is NOT in c4!
assert w35[0] == 0 and 0 not in c4
adj68_sc = adj65[:]
for u in supp_u:
    adj68_sc[q_idx[u]] |= (1 << 0)

# Verify strongly connected, oriented, source-free, sink-free!
for u in range(n65):
    assert ((adj68_sc[u] >> u) & 1) == 0
    assert adj68_sc[u] != 0, f"Sink {u}"
    assert in_mask(adj68_sc, u) != 0, f"Source {u}"
    for v in range(u + 1, n65):
        assert not (((adj68_sc[u] >> v) & 1) and ((adj68_sc[v] >> u) & 1)), f"Digon {u},{v}"

# BFS reachability from 0 and to 0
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

rev68 = [0] * n65
for u in range(n65):
    for v in range(n65):
        if (adj68_sc[u] >> v) & 1:
            rev68[v] |= (1 << u)
assert reachable(adj68_sc, 0) == all65, "Not forward SC"
assert reachable(rev68, 0) == all65, "Not backward SC"
print(f"D68_SC (n={n65}): verified ORIENTED, SOURCE-FREE, SINK-FREE, STRONGLY CONNECTED!")

# Now compute ALL QKs of any subdigraph H = D68_SC[sub]!
# Careful: since q_u -> 0, if 0 is in U_sub, a q_u in F_Q CAN 2-dominate 0 (at dist 1) and N^+_H(0) (at dist 2)!
# AND if 0 is in F_U, then q_u -> 0 means NO q_u can be in F_Q (not independent of 0)!
# Wait: since 0 is in U_sub, if F_Q is nonempty, 0 cannot be in F_U, and F_Q dominates 0 and N^+_H(0).
# Let's handle both cases EXACTLY:
#   Case A: F_Q = empty. Then F_U must be a QK of H[U_sub] that ALSO 2-dominates every q_u in Q_sub
#           (i.e. u in N^+_H[F_U] for all q_u in Q_sub).
#   Case B: F_Q != empty. Then 0 not in F_U!
#           Also, for every q_u in F_Q, u not in F_U (since u -> q_u).
#           And F_U is an independent set in H[U_sub \ {0}] (size <= 2!).
#           Given F_U (including F_U = empty!), which vertices of U_sub are 2-dominated by F_U U F_Q?
#           Since F_Q != empty, F_Q 2-dominates {0} U (N^+_H(0) & U_sub) (and does NOT 2-dominate any other U_sub vertex,
#           nor any other q_v unless v == 0, which doesn't exist since 0 not in supp_u!).
#           Wait: does q_u -> 0 -> v 2-dominate v in N^+_H(0)? YES! Does it 2-dominate q_v? NO (dist 3: q_u -> 0 -> v -> q_v)!
#           So F_Q MUST equal {q_u in Q_sub : u not in N^+_H[F_U]} (as long as that set is nonempty and disjoint from {q_u : u in F_U},
#           which is automatic since u in F_U => u in N^+_H[F_U]!).
#           And F_U U F_Q is a QK of H iff:
#             N^{++}_H[F_U] U (({0} U N^+_H(0)) & U_sub) covers ALL of U_sub!
def all_qks_in_d68_sc_sub(sub_mask):
    U_sub = sub_mask & all35
    Q_sub = sub_mask & Q0_mask
    res = []
    # Check F_U = 0 (empty) + all IS in U_sub of size 1, 2
    indep_U = [0] + all_indep_sets_in_sub(adj35, U_sub)
    has_0 = (U_sub >> 0) & 1
    dom_by_FQ = (((1 << 0) | adj35[0]) & U_sub) if has_0 else 0
    for FU in indep_U:
        np_FU = np_set(adj35, FU) & U_sub
        # Required Q_sub vertices not 2-dominated by FU
        # Wait: q_u in Q_sub is 2-dominated by FU iff u in np_FU (since unique in-neighbor of q_u is u!)
        FQ = 0
        tmp = Q_sub
        while tmp:
            lsb = tmp & -tmp
            q = lsb.bit_length() - 1
            u = supp_u[q - n35]
            if not ((np_FU >> u) & 1):
                FQ |= (1 << q)
            tmp ^= lsb
        if FQ == 0:
            if FU != 0 and npp_set_in_sub(adj35, FU, U_sub) == U_sub:
                res.append(FU)
        else:
            # Need 0 not in FU (since q_u -> 0)
            if (FU >> 0) & 1:
                continue
            # Check 2-domination of U_sub by FU U FQ
            cov_U = npp_set_in_sub(adj35, FU, U_sub) | dom_by_FQ
            if cov_U == U_sub:
                res.append(FU | FQ)
    return res

def is_valid_qk_d68_sc(F_mask):
    # Direct exact check on D68_SC
    verts = [v for v in range(n65) if (F_mask >> v) & 1]
    for i, u in enumerate(verts):
        for v in verts[i+1:]:
            if ((adj68_sc[u] >> v) & 1) or ((adj68_sc[v] >> u) & 1):
                return False
    return npp_set_in_sub(adj68_sc, F_mask, all65) == all65

def d_prune_d68_sc(F_mask):
    # Exact D-pruning: since FU has size <= 2, enumerate all subsets FU' of FU,
    # and determine the unique minimal FQ' subseteq FQ needed to 2-dominate Q0 (plus possibly 1 vertex of FQ if needed for 0)!
    FU = F_mask & all35
    FQ = F_mask & Q0_mask
    fu_verts = [v for v in range(n35) if (FU >> v) & 1]
    pruned = []
    for mask_bits in range(0, 1 << len(fu_verts)):
        sub_fu = 0
        for i, v in enumerate(fu_verts):
            if (mask_bits >> i) & 1:
                sub_fu |= (1 << v)
        np_fu = np_set(adj35, sub_fu)
        req_q = 0
        for u in supp_u:
            if not ((np_fu >> u) & 1):
                req_q |= (1 << q_idx[u])
        if (req_q & FQ) != req_q:
            continue
        if req_q != 0:
            cand = sub_fu | req_q
            if is_valid_qk_d68_sc(cand):
                pruned.append(cand)
        else:
            if sub_fu != 0 and is_valid_qk_d68_sc(sub_fu):
                pruned.append(sub_fu)
    return pruned

# Check Direct-2Step-U(D68_SC) and A5-pruned(D68_SC) (with FULL D-pruning over ALL IS S <= U!)
d2su_sc = set()
for u in range(n35):
    sub = all65 & ~npp_mask(adj68_sc, u)
    in_u = in_mask(adj68_sc, u)
    for qp in all_qks_in_d68_sc_sub(sub):
        if (qp & in_u) == 0:
            F = qp | (1 << u)
            assert is_valid_qk_d68_sc(F)
            for fp in d_prune_d68_sc(F):
                d2su_sc.add(fp)

a5p_sc = set()
for S in all_indep_sets_in_sub(adj35, all35):
    sub = all65 & ~np_set(adj68_sc, S)
    for qp in all_qks_in_d68_sc_sub(sub):
        out_qp = 0
        tmp = qp
        while tmp:
            lsb = tmp & -tmp
            x = lsb.bit_length() - 1
            out_qp |= adj68_sc[x]
            tmp ^= lsb
        F = qp | (S & ~out_qp)
        assert is_valid_qk_d68_sc(F)
        for fp in d_prune_d68_sc(F):
            a5p_sc.add(fp)

best_d2su = min(weight_of_mask(w65, Q & Q0_mask) for Q in d2su_sc)
best_a5p = min(weight_of_mask(w65, Q & Q0_mask) for Q in a5p_sc)
print(f"D68_SC Direct-2Step-U (D-pruned): count={len(d2su_sc)}, min = {best_d2su} ({float(best_d2su):.6f})")
print(f"D68_SC A5-pruned (ALL IS S<=U, FULL D-pruning): count={len(a5p_sc)}, min = {best_a5p} ({float(best_a5p):.6f})")
print(f"D68_SC UNION min = {min(best_d2su, best_a5p)} > 1/2? {min(best_d2su, best_a5p) > Fraction(1, 2)}")

# Also check true QK {12, 33} U req_Q
np_t = np_set(adj35, true_Q)
req_t = 0
for u in supp_u:
    if not ((np_t >> u) & 1):
        req_t |= (1 << q_idx[u])
true_F = true_Q | req_t
assert is_valid_qk_d68_sc(true_F)
print(f"D68_SC True QK weight = {weight_of_mask(w65, true_F & Q0_mask)} ({float(weight_of_mask(w65, true_F & Q0_mask)):.6f}) < 1/2!")
