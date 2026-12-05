from fractions import Fraction
from probe_init import decode_adj, closed_out, two_out, all_qks, exact_simplex_min_max_cov
from diag_alpha2_mminus import non_neighbors, weighted_king, king_pair, is_qk, is_sc, best_is
from inspect_w9 import is_acyclic, is_sf, is_2dicolorable, is_indep, find_qks_in_sub
from verify_w9_exact import run_iter_bwd_exact

# 1. Construct and verify G_8^KR:
# Vertices:
#   0 = u* (weight 0)
#   1, 2, 3 = B (C_3: 1->2->3->1, weights 2/9 each)
#   4, 5 = M^- (4->5, weights 1/6 each)
#   6 = s (S={6}, weight 0)
#   7 = a (in A \ B, weight 0)
# Non-edges (Gbar): complete bipartite between {1,2,3} and {0,4,5}?
#   Check Delta(Gbar): deg(1)=deg(2)=deg(3)=3, deg(0)=deg(4)=deg(5)=3, deg(6)=deg(7)=0!
#   Bipartite! So triangle-free => alpha(D) = 2!
# Arcs:
#   B = {1,2,3}: 1->2, 2->3, 3->1
#   M^- = {4,5}: 4->5
#   M^- -> u*: 4->0, 5->0
#   s = 6: 6->1, 6->2, 6->3, 6->7 (so A = N^+[6] = {6,7,1,2,3}, w(A) = 2/3)
#   a = 7: 7->4, 7->5 (so M = {4,5} subset N^{++}[6])
#   u* -> {6, 7}: 0->6, 0->7 (so u* not in N^{++}[6], and u*->7->{4,5} => M^- subset N^{++}[0]!)
#   Remaining pairs (must be oriented, no digons!):
#     {4, 5} vs {6}: 4->6, 5->6 (keeps 6 from reaching M^- directly!)
#     {7} vs {1, 2, 3}: 7->1, 7->2, 7->3 (or 1,2,3->7; either way 1,2,3 are in A already; let's use 1->7,2->7,3->7 so 7 doesn't beat S!)
# Wait: if 7->1,2,3,4,5 then w(N^+[7]) = 1! We MUST orient 1->7, 2->7, 3->7 so w(N^+[7]) = 1/3 < 2/3!

out8 = [set() for _ in range(8)]
arcs8 = [
    (1, 2), (2, 3), (3, 1),
    (4, 5),
    (4, 0), (5, 0),
    (6, 1), (6, 2), (6, 3), (6, 7),
    (7, 4), (7, 5),
    (0, 6), (0, 7),
    (4, 6), (5, 6),
    (1, 7), (2, 7), (3, 7),
]
for u, v in arcs8:
    out8[u].add(v)

# Verify oriented, SC, alpha<=2, Delta(Gbar)=3, bipartite Gbar
n = 8
digons = sum(1 for u in range(n) for v in range(u+1, n) if v in out8[u] and u in out8[v])
gbar = [non_neighbors(n, out8, u) for u in range(n)]
delta_gbar = max(len(x) for x in gbar)
tri_gbar = any((gbar[u] & gbar[v]) for u in range(n) for v in gbar[u])
adj8 = [sum(1 << v for v in out8[u]) for u in range(n)]
print(f"=== G_8^KR (adj={adj8}) ===")
print(f"  oriented={digons==0}, SC={is_sc(n, out8)}, alpha<=2={not tri_gbar}, Delta(Gbar)={delta_gbar}")

# Exact weights
w8 = [Fraction(0), Fraction(2, 9), Fraction(2, 9), Fraction(2, 9),
      Fraction(1, 6), Fraction(1, 6), Fraction(0), Fraction(0)]
assert sum(w8) == 1

# Check ALL IS of size <= 2
indep_sets = [(u,) for u in range(n)] + [
    (u, v) for u in range(n) for v in range(u+1, n) if v in gbar[u]
]
max_w = max(sum(w8[x] for x in closed_out(out8, S)) for S in indep_sets)
top_sets = [(S, sum(w8[x] for x in closed_out(out8, S)), len(closed_out(out8, S)), is_qk(n, out8, S))
            for S in indep_sets if sum(w8[x] for x in closed_out(out8, S)) >= Fraction(2, 3)]
print(f"  Max IS weight = {max_w}. Sets with cov >= 2/3:")
for item in top_sets:
    print("   ", item)

# Check with slight perturbation so S=(6,) is the UNIQUE IS-maximizer!
# Wait: (4, 1) covers {4, 5, 0, 6, 1, 2} => weight 1/6+1/6+2/9+2/9 = 7/9 > 2/3!!
# AHA! Let's check w(4, 1) = 7/9 > 2/3! So with 1/6, 1/6, (6,) is NOT the maximizer!
# To make (6,) the maximizer, we need 2/3 w(B) + w(M^-) <= w(B) => w(M^-) <= 1/3 w(B) => w(M^-) <= 1/4, w(B) >= 3/4!
# Wait: if w(B) = 3/4, then 2/3 w(B) = 1/2!!
# OH!! HOLD EVERYTHING!! CHECK THAT!!
print("  NOTE: (4,1) has cov 7/9 > 2/3! Let's check G_9^KR (M^- = C_3)!")

# Check G_9^KR: M^- = {4, 5, 6} is C_3 (each covers 2/3 of M^-!), s=7, a=8!
# Then (4, 1) covers 2/3 w(B) + 2/3 w(M^-) = 2/3 (w(B) + w(M^-)) = 2/3!
# And S = {7} covers w(B) = 2/3!
out9 = [set() for _ in range(9)]
arcs9 = [
    (1, 2), (2, 3), (3, 1),
    (4, 5), (5, 6), (6, 4),
    (4, 0), (5, 0), (6, 0),
    (7, 1), (7, 2), (7, 3), (7, 8),
    (8, 4), (8, 5), (8, 6),
    (0, 7), (0, 8),
    (4, 7), (5, 7), (6, 7),
    (1, 8), (2, 8), (3, 8),
]
for u, v in arcs9:
    out9[u].add(v)
n9 = 9
digons9 = sum(1 for u in range(n9) for v in range(u+1, n9) if v in out9[u] and u in out9[v])
gbar9 = [non_neighbors(n9, out9, u) for u in range(n9)]
delta_gbar9 = max(len(x) for x in gbar9)
tri_gbar9 = any((gbar9[u] & gbar9[v]) for u in range(n9) for v in gbar9[u])
adj9 = [sum(1 << v for v in out9[u]) for u in range(n9)]
# Choose w(B) = 2/3 + eps (e.g. 21/31 -> 7/31 each), w(M^-) = 10/31?
# Wait: 2/3 (w(B)+w(M^-)) = 2/3 < 21/31 = w(B)!
# And 2/3 w(B) = 14/31 < 1/2!!
w9 = [Fraction(0), Fraction(7, 31), Fraction(7, 31), Fraction(7, 31),
      Fraction(10, 93), Fraction(10, 93), Fraction(10, 93), Fraction(0), Fraction(0)]
assert sum(w9) == 1
S9 = best_is(n9, out9, w9)
U9 = set(range(n9)) - two_out(out9, S9)
u9 = weighted_king(out9, U9, w9)
print(f"=== G_9^KR (adj={adj9}) ===")
print(f"  oriented={digons9==0}, SC={is_sc(n9, out9)}, alpha<=2={not tri_gbar9}, Delta(Gbar)={delta_gbar9}")
print(f"  Unique IS-maximizer S={S9}, cov={sum(w9[x] for x in closed_out(out9, S9))}, is_qk={is_qk(n9, out9, S9)}, U={sorted(U9)}")
for b in [1, 2, 3]:
    cov_ub = sum(w9[x] for x in closed_out(out9, (u9, b)))
    print(f"  King-Repair pair ({u9}, {b}): is_qk={is_qk(n9, out9, (u9, b))}, cov={cov_ub} (< 1/2: {cov_ub < Fraction(1, 2)})")
qks9 = all_qks(n9, out9)
t9, _ = exact_simplex_min_max_cov(n9, out9, qks9, phi=False)
print(f"  Exact QK LP t* = {t9} (and Q=(1,4) is_qk={is_qk(n9, out9, (1,4))}, cov={sum(w9[x] for x in closed_out(out9, (1,4)))})")

# 2. Inspect W_11^both
adj11 = [240,512,304,0,165,139,0,262,1544,1,80]
n11, out11 = decode_adj(adj11)
W11 = set(range(8))
R11 = {8, 9, 10}
print(f"\n=== W_11^both (n={n11}) ===")
print(f"  SF(D)={is_sf(range(n11), out11)}, SF(D[W])={is_sf(W11, out11)}, 2-dicol(W)={is_2dicolorable(W11, out11)}, acyclic(R)={is_acyclic(R11, out11)}")
for label, Qw in [("Q0=(0,3)", {0, 3}), ("Q1=(1,4)", {1, 4}), ("Q1'=(1,4,6)", {1, 4, 6})]:
    res = run_iter_bwd_exact(n11, out11, Qw)
    print(f"  {label}: {res[0]} -> {res[1]} | trace={res[2]}")
