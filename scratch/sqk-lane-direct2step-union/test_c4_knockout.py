from fractions import Fraction
import sys

# 1. Reconstruct T10 and T32
adj0 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]
blow = [1, 1, 5, 5, 1, 1, 5, 5, 3, 5]

def build_t32():
    # Map each vertex i of T10 to a block of size blow[i]
    offsets = []
    cur = 0
    for b in blow:
        offsets.append(cur)
        cur += b
    n = cur
    adj = [0] * n
    for i in range(10):
        for j in range(10):
            if i == j:
                m = blow[i]
                if m > 1:
                    # regular tournament C_m: a -> (a+d) mod m for d = 1..(m-1)//2
                    half = (m - 1) // 2
                    for a in range(m):
                        for d in range(1, half + 1):
                            b = (a + d) % m
                            adj[offsets[i] + a] |= (1 << (offsets[i] + b))
            elif (adj0[i] >> j) & 1:
                for a in range(blow[i]):
                    for b in range(blow[j]):
                        adj[offsets[i] + a] |= (1 << (offsets[j] + b))
    return n, adj, offsets

n32, adj32, offsets = build_t32()
print(f"T32: n={n32}, offsets={offsets}")
# Verify tournament and source-free
for u in range(n32):
    assert ((adj32[u] >> u) & 1) == 0
    for v in range(u + 1, n32):
        assert (((adj32[u] >> v) & 1) ^ ((adj32[v] >> u) & 1)) == 1

def in_mask(adj, u):
    m = 0
    for v, a in enumerate(adj):
        if (a >> u) & 1:
            m |= (1 << v)
    return m

def npp_mask(adj, u):
    # N^{++}[u]
    out1 = adj[u]
    res = (1 << u) | out1
    tmp = out1
    while tmp:
        lsb = tmp & -tmp
        v = lsb.bit_length() - 1
        res |= adj[v]
        tmp ^= lsb
    return res

def find_kings_in_sub(adj, mask):
    # Only for tournament subdigraphs (alpha=1)
    kings = []
    tmp = mask
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        out1 = adj[u] & mask
        reach = (1 << u) | out1
        t2 = out1
        while t2:
            l2 = t2 & -t2
            v = l2.bit_length() - 1
            reach |= (adj[v] & mask)
            t2 ^= l2
        if (reach & mask) == mask:
            kings.append(u)
        tmp ^= lsb
    return kings

all32 = (1 << n32) - 1
k_in = set()
for v in range(n32):
    sub = all32 & ~((1 << v) | adj32[v])
    for x in find_kings_in_sub(adj32, sub):
        k_in.add(x)

non_kin = [u for u in range(n32) if u not in k_in]
print(f"T32 K_in size={len(k_in)}, non-K_in={non_kin}")
assert non_kin == [12], f"Expected [12], got {non_kin}"
assert npp_mask(adj32, 12) == all32, "12 must be a king of T32"

# Exact Bipartisan Set / LP weight w* on K_in of T10, then lifted to T32
# Actually let's solve exact LP for min_{w in Delta(V)} max_{x in K_in} w(N^+[x])
# Wait: on T10, K_in(T10) has 9 vertices (all except 4). Let's check bipartisan set of T10[K_in]!
# Even simpler: solve exact simplex on T10 quotient (10 variables) or direct linear system for bipartisan set!
k_in_10 = set()
all10 = (1 << 10) - 1
for v in range(10):
    sub = all10 & ~((1 << v) | adj0[v])
    for x in find_kings_in_sub(adj0, sub):
        k_in_10.add(x)
print("T10 K_in:", sorted(k_in_10), "non-K_in:", [i for i in range(10) if i not in k_in_10])

# Solve exact linear system for bipartisan set of T10[K_in_10] using Gaussian elimination over Fraction
def solve_linear(A, b):
    m = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(m):
        piv = None
        for r in range(col, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(m):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[col][c] for c in range(m + 1)]
    return [M[i][m] for i in range(m)]

# Find support of bipartisan set of T10[K_in_10] (odd subset S of K_in_10)
from itertools import combinations
k10_list = sorted(k_in_10)
bp10 = None
for sz in range(1, len(k10_list) + 1, 2):
    for S in combinations(k10_list, sz):
        # Solve M_S p = 0, sum p = 1
        A = []
        b = []
        for i in S[:-1]:
            row = []
            for j in S:
                if i == j:
                    row.append(Fraction(0))
                elif (adj0[i] >> j) & 1:
                    row.append(Fraction(1))
                else:
                    row.append(Fraction(-1))
            A.append(row)
            b.append(Fraction(0))
        A.append([Fraction(1)] * sz)
        b.append(Fraction(1))
        sol = solve_linear(A, b)
        if sol is None or any(x <= 0 for x in sol):
            continue
        p = {S[idx]: sol[idx] for idx in range(sz)}
        # Check M p <= 0 for all i in k10_list
        ok = True
        for i in k10_list:
            val = sum((Fraction(1) if (adj0[i] >> j) & 1 else (Fraction(-1) if (adj0[j] >> i) & 1 else Fraction(0))) * p[j] for j in S)
            if val > 0:
                ok = False
                break
        if ok:
            bp10 = p
            break
    if bp10:
        break

print("Bipartisan set of T10[K_in]:", bp10)

# Lift to T32: split bp10[i] equally among blow[i] vertices!
w32 = [Fraction(0)] * n32
for i, val in bp10.items():
    for a in range(blow[i]):
        w32[offsets[i] + a] = val / blow[i]

print("sum(w32) =", sum(w32), "supp size =", sum(1 for x in w32 if x > 0), "w32[12] =", w32[12])
max_kin = max(sum(w32[y] for y in range(n32) if y == x or ((adj32[x] >> y) & 1)) for x in k_in)
cov_12 = sum(w32[y] for y in range(n32) if y == 12 or ((adj32[12] >> y) & 1))
print(f"T32: max_{{x in K_in}} w(N^+[x]) = {max_kin} ({float(max_kin):.6f}), w(N^+[12]) = {cov_12} ({float(cov_12):.6f})")
assert max_kin == Fraction(441, 884), f"Got {max_kin}"
assert cov_12 == Fraction(149, 221), f"Got {cov_12}"

# 2. Build D_WLQK = T32[12 <- C_4] (n = 35)
# Vertices: 0..31 except 12 is replaced by 12, 32, 33, 34 forming C4: 12 -> 32 -> 33 -> 34 -> 12
n35 = 35
c4 = [12, 32, 33, 34]
c4_set = set(c4)
adj35 = [0] * n35
for u in range(n32):
    if u == 12:
        continue
    for v in range(n32):
        if v == 12:
            if (adj32[u] >> 12) & 1:
                for x in c4:
                    adj35[u] |= (1 << x)
        else:
            if (adj32[u] >> v) & 1:
                adj35[u] |= (1 << v)
# Arcs out of c4 to T32 \ {12}
for v in range(n32):
    if v != 12 and ((adj32[12] >> v) & 1):
        for x in c4:
            adj35[x] |= (1 << v)
# Internal C4 arcs: 12 -> 32 -> 33 -> 34 -> 12
for idx in range(4):
    adj35[c4[idx]] |= (1 << c4[(idx + 1) % 4])

# Verify oriented, source-free, alpha=2
for u in range(n35):
    assert ((adj35[u] >> u) & 1) == 0
    assert in_mask(adj35, u) != 0, f"Source {u}"
    for v in range(u + 1, n35):
        assert not (((adj35[u] >> v) & 1) and ((adj35[v] >> u) & 1)), f"Digon {u},{v}"

w35 = w32 + [Fraction(0), Fraction(0), Fraction(0)]
assert sum(w35) == 1

def all_indep_sets_in_sub(adj, mask):
    # Since alpha <= 2, independent sets are all singletons + non-adjacent pairs in mask
    verts = [v for v in range(len(adj)) if (mask >> v) & 1]
    res = []
    for i, u in enumerate(verts):
        res.append(1 << u)
        for v in verts[i+1:]:
            if not (((adj[u] >> v) & 1) or ((adj[v] >> u) & 1)):
                res.append((1 << u) | (1 << v))
    return res

def npp_set_in_sub(adj, S_mask, sub_mask):
    reach = S_mask
    tmp = S_mask
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        out1 = adj[u] & sub_mask
        reach |= out1
        t2 = out1
        while t2:
            l2 = t2 & -t2
            v = l2.bit_length() - 1
            reach |= (adj[v] & sub_mask)
            t2 ^= l2
        tmp ^= lsb
    return reach & sub_mask

def all_qks_in_sub_alpha2(adj, sub_mask):
    if sub_mask == 0:
        return [0]
    qks = []
    for S in all_indep_sets_in_sub(adj, sub_mask):
        if npp_set_in_sub(adj, S, sub_mask) == sub_mask:
            qks.append(S)
    return qks

def np_set(adj, S_mask):
    res = S_mask
    tmp = S_mask
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        res |= adj[u]
        tmp ^= lsb
    return res

def weight_of_mask(w, m):
    s = Fraction(0)
    tmp = m
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        s += w[u]
        tmp ^= lsb
    return s

all35 = (1 << n35) - 1

# Check Direct-2Step-1(D35)
d2s1_qks = set()
for u in range(n35):
    sub = all35 & ~npp_mask(adj35, u)
    in_u = in_mask(adj35, u)
    for qp in all_qks_in_sub_alpha2(adj35, sub):
        if (qp & in_u) == 0:
            d2s1_qks.add(qp | (1 << u))

# Check CL1(D35) and even IS-CL1(D35)!
cl1_qks = set()
is_cl1_qks = set()
for S in all_indep_sets_in_sub(adj35, all35):
    sub = all35 & ~np_set(adj35, S)
    for qp in all_qks_in_sub_alpha2(adj35, sub):
        # L_S(qp) = qp U (S \ N^+(qp))
        out_qp = 0
        tmp = qp
        while tmp:
            lsb = tmp & -tmp
            x = lsb.bit_length() - 1
            out_qp |= adj35[x]
            tmp ^= lsb
        Q = qp | (S & ~out_qp)
        is_cl1_qks.add(Q)
        if S.bit_count() == 1:
            cl1_qks.add(Q)

union_wlqk = d2s1_qks | cl1_qks
union_is_wlqk = d2s1_qks | is_cl1_qks

best_d2s1 = max(weight_of_mask(w35, np_set(adj35, Q)) for Q in d2s1_qks)
best_cl1 = max(weight_of_mask(w35, np_set(adj35, Q)) for Q in cl1_qks)
best_is_cl1 = max(weight_of_mask(w35, np_set(adj35, Q)) for Q in is_cl1_qks)
best_union = max(weight_of_mask(w35, np_set(adj35, Q)) for Q in union_is_wlqk)

# True QK {12, 33}
true_Q = (1 << 12) | (1 << 33)
assert npp_set_in_sub(adj35, true_Q, all35) == all35
true_val = weight_of_mask(w35, np_set(adj35, true_Q))

print(f"\n=== TARGET 1: D35 = T32[12 <- C_4] (n=35, oriented, sf, alpha=2) ===")
print(f"Direct-2Step-1 count={len(d2s1_qks)}, max cov = {best_d2s1} ({float(best_d2s1):.6f})")
print(f"CL1 count={len(cl1_qks)}, max cov = {best_cl1} ({float(best_cl1):.6f})")
print(f"IS-CL1 count={len(is_cl1_qks)}, max cov = {best_is_cl1} ({float(best_is_cl1):.6f})")
print(f"Direct-2Step-1 U IS-CL1 max cov = {best_union} ({float(best_union):.6f}) < 1/2!")
print(f"True QK {{12, 33}} cov = {true_val} ({float(true_val):.6f}) > 1/2!")

# 3. NOW CHECK TARGET 2: D65 = (T32[12 <- C_4])^+ (|U|=35, |Q0|=30, |V|=65)
supp_u = [u for u in range(n35) if w35[u] > 0]
assert len(supp_u) == 30
q_idx = {u: n35 + i for i, u in enumerate(supp_u)}
n65 = n35 + len(supp_u)
adj65 = adj35[:] + [0] * len(supp_u)
for u in supp_u:
    adj65[u] |= (1 << q_idx[u])

w65 = [Fraction(0)] * n65
for u in supp_u:
    w65[q_idx[u]] = w35[u]
Q0_mask = ((1 << n65) - 1) ^ all35

# In D65, any QK of any induced subdigraph H = D65[sub] decomposes cleanly!
# Since Q0 vertices are sinks with unique in-neighbor u in U:
# For any sub_mask: let U_sub = sub_mask & all35, Q_sub = sub_mask & Q0_mask.
# A set F = F_U U F_Q is a QK of H iff:
#   - F_U is a QK of H[U_sub] (because Q_sub vertices have out-degree 0, so they cannot help 2-dominate U_sub!)
#   - F_Q = { q_u in Q_sub : q_u not in N^{++}_H[F_U] }!
# Wait: since q_u has NO arcs to anything, q_u is independent of F_U iff u not in F_U;
# and q_u in N^{++}_H[F_U] iff u in N^+_H[F_U] (since unique in-neighbor of q_u is u!).
# So F_Q = { q_u in Q_sub : u not in N^+_H[F_U] }, which is UNIQUELY determined by F_U!!
def all_qks_in_d65_sub(sub_mask):
    U_sub = sub_mask & all35
    Q_sub = sub_mask & Q0_mask
    res = []
    for FU in all_qks_in_sub_alpha2(adj35, U_sub):
        # Which u in U_sub are in N^+_H[FU]?
        np_FU = np_set(adj35, FU) & U_sub
        FQ = 0
        tmp = Q_sub
        while tmp:
            lsb = tmp & -tmp
            q = lsb.bit_length() - 1
            u = supp_u[q - n35]
            if not ((np_FU >> u) & 1):
                FQ |= (1 << q)
            tmp ^= lsb
        res.append(FU | FQ)
    return res

def d_prune_qks(F_mask):
    # All subsets F' subseteq F_mask that are QKs of D65!
    # Since F_mask is already independent in D65, we check which vertices of F_mask can be dropped
    # Actually: FU = F_mask & all35 must still 2-dominate all35!
    # And FQ' must be EXACTLY {q_u : u not in N^+_{D65}[FU']}!
    # Wait: if F_mask is already a QK of D65, dropping any vertex from FU might break 2-domination of U,
    # while dropping q_u is valid iff u in N^+_{D65}[FU']!
    # Let's check ALL subsets of FU (size <= 2, so at most 4 subsets!), and for each FU' that 2-dominates U,
    # its required Q0 set is req_Q(FU') = {q_u : u not in N^+_{D65}[FU']}.
    # If req_Q(FU') subseteq F_mask, then FU' U req_Q(FU') is a D-pruned QK subset of F_mask!
    FU = F_mask & all35
    FQ = F_mask & Q0_mask
    fu_verts = [v for v in range(n35) if (FU >> v) & 1]
    pruned = []
    for mask_bits in range(1, 1 << len(fu_verts)):
        sub_fu = 0
        for i, v in enumerate(fu_verts):
            if (mask_bits >> i) & 1:
                sub_fu |= (1 << v)
        if npp_set_in_sub(adj35, sub_fu, all35) == all35:
            np_fu = np_set(adj35, sub_fu)
            req_q = 0
            for u in supp_u:
                if not ((np_fu >> u) & 1):
                    req_q |= (1 << q_idx[u])
            if (req_q & FQ) == req_q:
                pruned.append(sub_fu | req_q)
    return pruned

all65 = (1 << n65) - 1

# A) Direct-2Step-U(D65): single u in U
d2su_qks = set()
for u in range(n35):
    sub = all65 & ~npp_mask(adj65, u)
    in_u = in_mask(adj65, u)
    for qp in all_qks_in_d65_sub(sub):
        if (qp & in_u) == 0:
            F = qp | (1 << u)
            d2su_qks.add(F)

# B) A5-pruned(D65) with FULL D-pruning over ALL independent sets S subseteq U!
a5_pruned_qks = set()
for S in all_indep_sets_in_sub(adj35, all35):
    sub = all65 & ~np_set(adj65, S)
    for qp in all_qks_in_d65_sub(sub):
        out_qp = 0
        tmp = qp
        while tmp:
            lsb = tmp & -tmp
            x = lsb.bit_length() - 1
            out_qp |= adj65[x]
            tmp ^= lsb
        F = qp | (S & ~out_qp)
        for fp in d_prune_qks(F):
            a5_pruned_qks.add(fp)

best_d2su = min(weight_of_mask(w65, Q & Q0_mask) for Q in d2su_qks)
best_a5p = min(weight_of_mask(w65, Q & Q0_mask) for Q in a5_pruned_qks)
best_union_fsqk = min(best_d2su, best_a5p)

# True QK in D65
np_true = np_set(adj35, true_Q)
req_q_true = 0
for u in supp_u:
    if not ((np_true >> u) & 1):
        req_q_true |= (1 << q_idx[u])
true_F65 = true_Q | req_q_true
true_fsqk_val = weight_of_mask(w65, true_F65 & Q0_mask)

print(f"\n=== TARGET 2: D65 = (T32[12 <- C_4])^+ (|U|=35, |Q0|=30, |V|=65, oriented, alpha(U)=2) ===")
print(f"Direct-2Step-U count={len(d2su_qks)}, min w(Q cap Q0) = {best_d2su} ({float(best_d2su):.6f}) > 1/2!")
print(f"A5-pruned (ALL IS S<=U, FULL D-pruning) count={len(a5_pruned_qks)}, min w(Q cap Q0) = {best_a5p} ({float(best_a5p):.6f}) > 1/2!")
print(f"Direct-2Step-U U A5-pruned min = {best_union_fsqk} ({float(best_union_fsqk):.6f}) > 1/2!!")
print(f"True QK {{12, 33}} U req_Q has weight = {true_fsqk_val} ({float(true_fsqk_val):.6f}) < 1/2!")
