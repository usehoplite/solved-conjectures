from fractions import Fraction
from audit_l259 import (
    bits, is_oriented, is_sc, alpha_le_2, n_plus_closed, n_pp_closed,
    all_is, all_qks
)
from probe_target2 import king_pairs, exact_lp_family

# 1. Inspect G_9^{D3}
G9_D3 = [400, 4, 264, 386, 398, 95, 153, 32, 2]
n = 9
gbar = [0] * n
for i in range(n):
    for j in range(n):
        if i != j and not ((G9_D3[i] >> j) & 1) and not ((G9_D3[j] >> i) & 1):
            gbar[i] |= (1 << j)
max_deg_gbar = max(bin(x).count("1") for x in gbar)
qks = all_qks(G9_D3)
K = king_pairs(G9_D3)
t_qk, w_qk, _ = exact_lp_family(G9_D3, qks)
t_K, w_K, _ = exact_lp_family(G9_D3, K)
print(f"=== G_9^D3 (n=9) ===")
print(f"  oriented={is_oriented(G9_D3)}, SC={is_sc(G9_D3)}, alpha<=2={alpha_le_2(G9_D3)}, Delta(Gbar)={max_deg_gbar}")
print(f"  N_Gbar(0) = {bits(gbar[0], n)}")
print(f"  #QKs={len(qks)}, #K={len(K)}, QK LP={t_qk}, K(D) LP={t_K}")
# Find a clean rational weight vector w where S=(4,) is unique IS-maximizer!
# Look at N^+[4] = bits((1<<4) | G9_D3[4], 9)
print(f"  N^+[4] = {bits(n_plus_closed(G9_D3, (4,)), n)}, N^++[4] = {bits(n_pp_closed(G9_D3, (4,)), n)}")
U4 = [v for v in range(n) if not ((n_pp_closed(G9_D3, (4,)) >> v) & 1)]
print(f"  U(4) = {U4}")
for b in bits(gbar[0], n):
    p = tuple(sorted((0, b)))
    unc = [v for v in range(n) if not ((n_pp_closed(G9_D3, p) >> v) & 1)]
    print(f"  KR pair {p}: is_QK={p in qks}, uncovered={unc}")
# Test clean weights: w = (0, 1/4, 1/4, 1/4, 0, 1/12, 1/12, 1/12, 0)? Let's check N^+[4] first!
for v in range(n):
    print(f"  v={v}: N^+={bits(G9_D3[v], n)}, N_Gbar={bits(gbar[v], n)}")

# Test uniform weight on N^+(4) = {1,2,3,7,8} or on {1,2,3} + {5,6,7,8}
iss = all_is(G9_D3)
for w_int in [
    [0, 3, 3, 3, 0, 0, 0, 1, 1],
    [0, 5, 5, 5, 0, 1, 1, 2, 2],
    [0, 4, 4, 4, 0, 0, 0, 1, 0],
    [0, 1, 1, 1, 0, 0, 0, 0, 0],
]:
    s = sum(w_int)
    w = [Fraction(x, s) for x in w_int]
    best = max(sum(w[v] for v in bits(n_plus_closed(G9_D3, S), n)) for S in iss)
    maxs = [S for S in iss if sum(w[v] for v in bits(n_plus_closed(G9_D3, S), n)) == best]
    print(f"  w_int={w_int}: best_IS={best}, maximizers={maxs}")

# 2. Inspect W_11^both Strong-P and Bridge-with-Drop Y^(0)
print("\n=== W_11^both detailed check ===")
W11 = [240, 512, 304, 0, 165, 139, 0, 262, 1544, 1, 80]
n = 11
W = list(range(8))
R = [8, 9, 10]
W_mask = sum(1 << v for v in W)
R_mask = sum(1 << v for v in R)
# Check Q0=(0,3), Q1=(1,4) Strong-P in D[W]:
# Strong-P: Q0, Q1 are disjoint QKs of D[W] with |Q0| + |Q1| <= |W|/2? Wait: |W|=8, |Q0|=2, |Q1|=2,
# and N^+_W[Q0] union N^+_W[Q1] = W (1-covering)!
n1_W = {}
for Q in [(0, 3), (1, 4)]:
    m1 = 0
    for u in Q: m1 |= (1 << u) | (W11[u] & W_mask)
    n1_W[Q] = m1
    print(f"  Q={Q}: N^+_W[Q]={bits(m1, n)}, N^+_D[Q]={bits(n_plus_closed(W11, Q), n)}, N^++_D[Q]={bits(n_pp_closed(W11, Q), n)}")
print(f"  N^+_W[Q0] | N^+_W[Q1] == W: {(n1_W[(0,3)] | n1_W[(1,4)]) == W_mask}")
print(f"  Q0 disjoint Q1: {set((0,3)).isdisjoint(set((1,4)))}")
# Bridge-with-Drop for Side i (Q_W = Q_i):
# U_i = V \ N^++_D[Q_i] subset R
# B_i = N^-_W(U_i) = {v in W : exists r in U_i, v -> r}? Wait: in Bridge-with-Drop (Lane 252/255):
# We pick a QK Q_R of D[U_i], then B = {v in W : exists r in Q_R, v -> r} (or r -> v)?
# Let's print ALL arcs between R and W, and inside R!
print("  Arcs inside R={8,9,10}:")
for r in R:
    print(f"    {r} -> in R: {bits(W11[r] & R_mask, n)}, in W: {bits(W11[r] & W_mask, n)}, in from W: {[v for v in W if (W11[v]>>r)&1]}")
print("  Arcs inside W={0..7}:")
for v in W:
    print(f"    {v} -> in W: {bits(W11[v] & W_mask, n)}")
# For Side 0: U_0 = {9, 10}. In D[{9,10}], 9->10? No, 9->0, 10->4,6. So {9,10} is independent, unique QK of D[U_0] is Q_R = {9, 10}!
# Vertices in W with arc from Q_R: N^+_W(Q_R) = {0, 4, 6}.
# Vertices in W with arc to Q_R: N^-_W(Q_R) = {1}.
# Remaining vertices in W \ (N^+_W[Q_R] U N^-_W(Q_R)) = {2, 3, 5, 7}!
# Wait: why was Y^(0) = {2, 5, 7} (excluding 3)?! Because 3 in Q_0! Wait: what about Side 1 Q_1 = {1, 4}?!
# For Side 1: U_1 = {10}. Unique QK of D[U_1] is Q_R = {10}.
# N^+_W(10) = {4, 6}, N^-_W(10) = empty!
# Notice: Q_0 = {0, 3} -> Q_0 \ N^+_W(Q_R) = {3}, and N^+_W[3] = {3}, so Y^(0) = W \ (N^+_W(Q_R) U N^-_W(Q_R) U N^+_W[Q_0 \ B]) = {2, 5, 7}!!
# Check Side 1: Q_1 = {1, 4}, N^+_W(10) = {4, 6} -> B = {4} (blocked in Q_1!), Q_1 \ B = {1}, N^+_W[1] = {1}? Wait: W11[1] = 512 = 1<<9 (in R!), so N^+_W[1] = {1}!
# Wait: then W \ ({4, 6} U {1}) = {0, 2, 3, 5, 7}! Why did Y^(0) = {2, 5, 7} on Side 1 too?!
# Let's check N^++_W[1] or N^+_W[1] and N^-_W(Q_1 \ B)!
for idx, (Q, U) in enumerate([((0, 3), [9, 10]), ((1, 4), [10])]):
    # Q_R = U (both are independent!)
    out_QR = 0
    in_QR = 0
    for r in U:
        out_QR |= (W11[r] & W_mask)
        for v in W:
            if (W11[v] >> r) & 1: in_QR |= (1 << v)
    B_drop = [q for q in Q if ((out_QR >> q) & 1) or ((in_QR >> q) & 1)]
    Q_keep = [q for q in Q if q not in B_drop]
    # In Lemma 6.4: Y^(0) = W \ (N^+_D(Q_R) U N^-_D(Q_R) U N^++_W[Q_keep]?) Let's check!
    m1_keep = 0
    for q in Q_keep: m1_keep |= (1 << q) | (W11[q] & W_mask)
    m2_keep = m1_keep
    for u in bits(m1_keep, n): m2_keep |= (W11[u] & W_mask)
    # Also vertices in W that have an arc to Q_keep? No, let's check both!
    rem1 = W_mask & ~(out_QR | in_QR | m1_keep)
    rem2 = W_mask & ~(out_QR | m2_keep)
    # Wait: in Lane 252/255 Bridge-with-Drop:
    # Y^(0) = {v in W : v not in N^++_D[Q_R U Q_keep]}!
    m2_union = n_pp_closed(W11, list(U) + list(Q_keep))
    Y0 = W_mask & ~m2_union
    print(f"  Side {idx} Q={Q}, Q_R={U}: B_drop={B_drop}, Q_keep={Q_keep}, W \\ N^++_D[Q_R U Q_keep] = {bits(Y0, n)}")
