from fractions import Fraction
from exact_lp import solve_minimax_lp

adj0 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]
blow = [1, 1, 5, 5, 1, 1, 5, 5, 3, 5]

def build_t32():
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

def in_mask(adj, u):
    m = 0
    for v, a in enumerate(adj):
        if (a >> u) & 1:
            m |= (1 << v)
    return m

def npp_mask(adj, u):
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

assert [u for u in range(n32) if u not in k_in] == [12]

# Quotient LP on the 10 blocks of T32:
# For a block i in K_in(T10) (i != 4), any vertex x in block i has N^+[x] containing:
#   - (blow[i] + 1) / (2 * blow[i]) of block i's total weight
#   - all of block j's weight for j != i with i -> j in T10
A_rows = []
for i in range(10):
    if i == 4:
        continue
    row = []
    for j in range(10):
        if i == j:
            row.append(Fraction(blow[i] + 1, 2 * blow[i]))
        elif (adj0[i] >> j) & 1:
            row.append(Fraction(1))
        else:
            row.append(Fraction(0))
    A_rows.append(row)

t_opt, w_blocks = solve_minimax_lp(A_rows)
print(f"T32 quotient LP optimal value: {t_opt} ({float(t_opt):.6f})")
print("Block weights:", [(i, str(w_blocks[i])) for i in range(10)])
assert t_opt == Fraction(441, 884)

w32 = [Fraction(0)] * n32
for i in range(10):
    for a in range(blow[i]):
        w32[offsets[i] + a] = w_blocks[i] / blow[i]

print("sum(w32) =", sum(w32), "supp size =", sum(1 for x in w32 if x > 0), "w32[12] =", w32[12])
max_kin = max(sum(w32[y] for y in range(n32) if y == x or ((adj32[x] >> y) & 1)) for x in k_in)
cov_12 = sum(w32[y] for y in range(n32) if y == 12 or ((adj32[12] >> y) & 1))
print(f"T32: max_{{x in K_in}} w(N^+[x]) = {max_kin}, w(N^+[12]) = {cov_12}")
assert max_kin == Fraction(441, 884)
assert cov_12 == Fraction(149, 221)

# 2. Build D_WLQK = T32[12 <- C_4] (n = 35)
n35 = 35
c4 = [12, 32, 33, 34]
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
for v in range(n32):
    if v != 12 and ((adj32[12] >> v) & 1):
        for x in c4:
            adj35[x] |= (1 << v)
for idx in range(4):
    adj35[c4[idx]] |= (1 << c4[(idx + 1) % 4])

# Split w32[12] equally among the 4 vertices of C4!
w35 = w32[:] + [Fraction(0), Fraction(0), Fraction(0)]
for x in c4:
    w35[x] = w32[12] / 4
assert sum(w35) == 1

def all_indep_sets_in_sub(adj, mask):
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

d2s1_qks = set()
for u in range(n35):
    sub = all35 & ~npp_mask(adj35, u)
    in_u = in_mask(adj35, u)
    for qp in all_qks_in_sub_alpha2(adj35, sub):
        if (qp & in_u) == 0:
            d2s1_qks.add(qp | (1 << u))

cl1_qks = set()
is_cl1_qks = set()
for S in all_indep_sets_in_sub(adj35, all35):
    sub = all35 & ~np_set(adj35, S)
    for qp in all_qks_in_sub_alpha2(adj35, sub):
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

union_is_wlqk = d2s1_qks | is_cl1_qks
best_d2s1 = max(weight_of_mask(w35, np_set(adj35, Q)) for Q in d2s1_qks)
best_cl1 = max(weight_of_mask(w35, np_set(adj35, Q)) for Q in cl1_qks)
best_is_cl1 = max(weight_of_mask(w35, np_set(adj35, Q)) for Q in is_cl1_qks)
best_union = max(weight_of_mask(w35, np_set(adj35, Q)) for Q in union_is_wlqk)

true_Q = (1 << 12) | (1 << 33)
assert npp_set_in_sub(adj35, true_Q, all35) == all35
true_val = weight_of_mask(w35, np_set(adj35, true_Q))

print(f"\n=== TARGET 1: D35 = T32[12 <- C_4] (n=35, oriented, sf, SC, alpha=2) ===")
print(f"Direct-2Step-1 count={len(d2s1_qks)}, max cov = {best_d2s1} ({float(best_d2s1):.6f})")
print(f"CL1 count={len(cl1_qks)}, max cov = {best_cl1} ({float(best_cl1):.6f})")
print(f"IS-CL1 count={len(is_cl1_qks)}, max cov = {best_is_cl1} ({float(best_is_cl1):.6f})")
print(f"Direct-2Step-1 U IS-CL1 max cov = {best_union} ({float(best_union):.6f}) < 1/2!")
print(f"True QK {{12, 33}} cov = {true_val} ({float(true_val):.6f}) > 1/2!")

# 3. NOW CHECK TARGET 2: D65 = (T32[12 <- C_4])^+ (|U|=35, |Q0|=30, |V|=65)
supp_u = [u for u in range(n35) if w35[u] > 0]
print(f"\nSupport of w35: size={len(supp_u)}, C4 in supp? {[x for x in c4 if w35[x] > 0]}")
q_idx = {u: n35 + i for i, u in enumerate(supp_u)}
n65 = n35 + len(supp_u)
adj65 = adj35[:] + [0] * len(supp_u)
for u in supp_u:
    adj65[u] |= (1 << q_idx[u])

w65 = [Fraction(0)] * n65
for u in supp_u:
    w65[q_idx[u]] = w35[u]
Q0_mask = ((1 << n65) - 1) ^ all35

def all_qks_in_d65_sub(sub_mask):
    U_sub = sub_mask & all35
    Q_sub = sub_mask & Q0_mask
    res = []
    for FU in all_qks_in_sub_alpha2(adj35, U_sub):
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

# C) Also check Direct-2Step-U with FULL D-pruning (just in case!)
d2su_pruned_qks = set()
for F in d2su_qks:
    for fp in d_prune_qks(F):
        d2su_pruned_qks.add(fp)

best_d2su = min(weight_of_mask(w65, Q & Q0_mask) for Q in d2su_qks)
best_d2su_p = min(weight_of_mask(w65, Q & Q0_mask) for Q in d2su_pruned_qks)
best_a5p = min(weight_of_mask(w65, Q & Q0_mask) for Q in a5_pruned_qks)
best_union_fsqk = min(best_d2su_p, best_a5p)

np_true = np_set(adj35, true_Q)
req_q_true = 0
for u in supp_u:
    if not ((np_true >> u) & 1):
        req_q_true |= (1 << q_idx[u])
true_F65 = true_Q | req_q_true
true_fsqk_val = weight_of_mask(w65, true_F65 & Q0_mask)

print(f"\n=== TARGET 2: D65 = (T32[12 <- C_4])^+ (|U|=35, |Q0|={len(supp_u)}, |V|={n65}, oriented, alpha(U)=2) ===")
print(f"Direct-2Step-U (unpruned) count={len(d2su_qks)}, min = {best_d2su} ({float(best_d2su):.6f}) > 1/2!")
print(f"Direct-2Step-U (D-pruned) count={len(d2su_pruned_qks)}, min = {best_d2su_p} ({float(best_d2su_p):.6f}) > 1/2!")
print(f"A5-pruned (ALL IS S<=U, FULL D-pruning) count={len(a5_pruned_qks)}, min = {best_a5p} ({float(best_a5p):.6f}) > 1/2!")
print(f"Direct-2Step-U U A5-pruned (BOTH D-pruned) min = {best_union_fsqk} ({float(best_union_fsqk):.6f}) > 1/2!!")
print(f"True QK {{12, 33}} U req_Q has weight = {true_fsqk_val} ({float(true_fsqk_val):.6f}) < 1/2!")
