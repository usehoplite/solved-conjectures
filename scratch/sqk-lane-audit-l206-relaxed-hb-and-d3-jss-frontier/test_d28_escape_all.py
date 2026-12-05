from fractions import Fraction
from build_d14_and_target3 import is_sc, count_sp, check_upgraded_thm21
from verify_d14_and_target3 import build_D14

def all_qks_fast(n, out):
    adj = [0]*n; r2 = [0]*n
    for u in range(n):
        adj[u] |= (1 << u); r2[u] |= (1 << u)
        for v in out[u]:
            adj[u] |= (1 << v); adj[v] |= (1 << u)
            r2[u] |= (1 << v)
            for w in out[v]: r2[u] |= (1 << w)
    all_mask = (1 << n) - 1
    # Suffix union of r2 for pruning
    suf_r2 = [0]*(n + 1)
    for v in range(n - 1, -1, -1):
        suf_r2[v] = suf_r2[v + 1] | r2[v]
    qks = []
    def bt(v, cur, forb, cov):
        if cov == all_mask:
            qks.append(cur)
        if v == n or (cov | suf_r2[v]) != all_mask:
            return
        # Include v first if allowed
        if not ((forb >> v) & 1):
            bt(v + 1, cur | (1 << v), forb | adj[v], cov | r2[v])
        bt(v + 1, cur, forb, cov)
    # Wait: if we append when cov == all_mask AND keep recursing, we'd duplicate cur on the bt(v+1, cur, ...) branch!
    # Only append at v == n!
    qks = []
    def bt2(v, cur, forb, cov):
        if v == n:
            if cov == all_mask:
                qks.append(cur)
            return
        if (cov | suf_r2[v]) != all_mask:
            return
        if not ((forb >> v) & 1):
            bt2(v + 1, cur | (1 << v), forb | adj[v], cov | r2[v])
        bt2(v + 1, cur, forb, cov)
    bt2(0, 0, 0, 0)
    return qks

def build_D28_Escape_All():
    # K = {0, 1, 2, 3}
    # A = {4, 5, 6} (C_3)
    # P_7 = {7..13} (Paley tournament)
    # P_7' = {14..20} (Paley tournament; 14+j -> 7+j, and 7+i -> 14+j for i != j -> 14-tournament!)
    # B_p = {21..27} (7 blocked vertices p_0..p_6 in P_0):
    #   - 0 -> p_i
    #   - p_i -> {4, 5, 6} (3-blocked by A!)
    #   - p_i -> 7+i, and {7+j : j != i} -> p_i
    #   - p_i NON-ADJACENT to P_7' = {14..20}
    #   - Make B_p a tournament (or clique) so NO two p_i can be in Q together!
    #     Wait: if p_0 -> p_1 -> ... (Paley tournament on B_p!), then p_0 reaches 3 other p_j's,
    #     still p_0 misses {10, 12, 13} in P_7, AND {p_0, 14+j} STILL misses a vertex of {10, 12, 13}!
    n, out = build_D14()
    for _ in range(14): out.append(set())
    n = 28
    # P_7' = {14..20}: Paley tournament + 14+j -> 7+j, and 7+i -> 14+j (i != j)
    for x in range(7):
        out[0].add(14 + x)
        out[14 + x].add(7 + x)
        for d in [1, 2, 4]:
            out[14 + x].add(14 + (x + d) % 7)
        for y in range(7):
            if y != x:
                out[7 + y].add(14 + x)
    # B_p = {21..27}: Paley tournament on B_p
    for i in range(7):
        p = 21 + i
        out[0].add(p)
        out[p].add(4); out[p].add(5); out[p].add(6)
        out[p].add(7 + i)
        for j in range(7):
            if j != i: out[7 + j].add(p)
        for d in [1, 2, 4]:
            out[p].add(21 + (i + d) % 7)
    return n, out

n, out = build_D28_Escape_All()
print("Built D28, SC =", is_sc(n, out))
qks = all_qks_fast(n, out)
disj_k = [q for q in qks if (q & 0b1111) == 0]
sp = count_sp(n, out, qks)
std, up, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
print(f"D28_Escape_All: SC={is_sc(n,out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}, leaves={lcnt}")
print(f"  Std2.1={std}, Up2.1'={up}, det={det}")

# Now check EXACT JSS of D28_Escape_All!!
# Look at the symmetric mixture:
#   mu = (1/4) delta_K + (3/4) * (1/21) sum_{j in {1,2,3}} sum_{x in P_7} delta_{B_j u {x}} ??
# WAIT A SECOND!! CHECK THAT MIXTURE!!
# Let B_1 = {1, 5}, B_2 = {2, 6}, B_3 = {3, 4}.
# For each j in {1, 2, 3} and each x in P_7 = {7..13}, Q_{j,x} = B_j u {x} IS a valid QK of D28!
# Check inclusion & 1-coverage of EVERY vertex in:
#   mu = (1/4) delta_K + (1/4) * (1/7) sum_{x in P_7} (delta_{B_1 u {x}} + delta_{B_2 u {x}} + delta_{B_3 u {x}})!!
# 1. k_0 = 0: inc = 1/4, cov = 1/4 + 3/4 = 1!
# 2. k_j (j=1,2,3): inc = 1/4 + 1/4 = 1/2, cov = 1/4 + 3/4 = 1!
# 3. a in A={4,5,6}: inc = 1/4, cov = 1/4 + 3/4 = 1!
# 4. x in P_7: inc = 3/4 * (1/7) = 3/28 <= 1/2; cov = 1/4 + 3/4 * (4/7) = 19/28 >= 1/2!
# 5. y in P_7': inc = 0; cov = 1/4 + 3/4 * (6/7) = 25/28 >= 1/2!
# 6. p_i in B_p: inc = 0; cov = 1/4 + 3/4 * (6/7) = 25/28 >= 1/2!!
# WAIT A SECOND!!
# CHECK THAT!!
# Even though EVERY p_i has ZERO single-vertex residual half-blocker in F_j = P_7 u P_7',
# the **7-vertex uniform distribution on P_7** (i.e. Relaxed-JSS on P_7, NOT on all of F_j = P_7 u P_7'!)
# gives EVERY p_i coverage 6/7 >= 1/2 (in fact 6/7 > 1/2!!),
# AND gives EVERY y in P_7' coverage 6/7 >= 1/2!!
weights = {}
K_mask = sum(1 << k for k in [0,1,2,3])
weights[K_mask] = Fraction(1, 4)
bases = [[1, 5], [2, 6], [3, 4]]
for B in bases:
    for x in range(7, 14):
        qm = sum(1 << v for v in B) | (1 << x)
        assert qm in qks, f"Not a QK: {B + [x]}"
        weights[qm] = weights.get(qm, Fraction(0)) + Fraction(1, 28)
assert sum(weights.values()) == 1
inc = [Fraction(0)]*n
cov = [Fraction(0)]*n
for qm, w in weights.items():
    np_m = qm
    for u in range(n):
        if (qm >> u) & 1:
            inc[u] += w
            for v in out[u]: np_m |= (1 << v)
    for v in range(n):
        if (np_m >> v) & 1: cov[v] += w
print(f"  Exact Fraction JSS check on D28: max_inc={max(inc)} (<=1/2: {max(inc)<=Fraction(1,2)}), min_cov={min(cov)} (>=1/2: {min(cov)>=Fraction(1,2)})")
