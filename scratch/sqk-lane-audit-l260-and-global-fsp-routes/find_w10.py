from fractions import Fraction
import random
import sys
sys.path.insert(0, 'scratch/sqk-lane-audit-l260-and-global-fsp-routes')
from test_t1 import (
    in_adj, is_sf, is_sink_free, is_oriented, is_sc, compute_ASU,
    closed_out, is_indep_qk, all_indep_qks, solve_fsp_lp,
    get_L_pure_and_seed
)

# Construction idea for W10_PureSeed:
# 10 vertices:
#   hub h = 4 -> T = {2, 5, 8} (independent)
#   blockers X = [1, 6, 9] with 1->2, 6->5, 9->8, pairwise NON-adjacent (or on a 6-cycle/digons)
#   wait: in W10_PureSeed, Full FSP = 1!
#   HOW can Full FSP = 1 on 10 vertices?!
#   Wait: Full FSP = 1 means there is a distribution over independent QKs with E|Q| <= 5
#   where EVERY vertex is 1-covered with probability 1!
#   That means there is a SINGLE independent QK (a KERNEL!) Q of size <= 5 that 1-covers ALL 10 vertices!!
#   OR a convex combination of KERNELS (each 1-covering ALL 10 vertices) with E|Q| <= 5!
#   CHECK THAT! If {0, 4} is a 2-vertex QK (not necessarily a kernel), and there is a kernel of size <= 5,
#   then Full FSP = 1!
#
#   Let's also check: why did Lane 260 say:
#     "hub-4 Case 1 starvation combined with NIF peeling dropping {2, 5, 8} into W \ W_bad instead of R"
#   Notice: for {2, 5, 8} to drop into W \ W_bad during NIF peeling, {2, 5, 8} must have out-neighbors
#   that get deleted in A_v (or J) so {2, 5, 8} become isolated in D - B!
#   In W7_Pure, {4, 5, 6} -> {0} did that!
#   So let's set {2, 5, 8} -> {0} (or {2,5,8} -> subset of {0, 3, 7})!
#   And to prevent S_v from containing >=2 of {2, 5, 8}:
#   Each of 2, 5, 8 has an extra in-neighbor from X = {1, 6, 9} (say 1->2, 6->5, 9->8),
#   and NO vertex v has >=2 of {1, 6, 9} in A_v (except possibly v=0 if 0 doesn't have 4 in A_0 —
#   WAIT: 0 is NOT adjacent to 4, so 4 is NOT in A_0!! Thus 0 CAN have 0 -> {1, 6, 9} and STILL
#   NONE of {2, 5, 8} is in S_0 because 4 -> {2, 5, 8} and 4 not in A_0!!).
#   WHOA!! READ THAT AGAIN!!
#   If 0 -> {1, 6, 9}, and 4 is NOT in A_0, then S_0 does NOT contain ANY of {2, 5, 8}!!
#   AND {0, 4} 1-covers {0, 1, 6, 9, 4, 2, 5, 8} (8 of 10 vertices!!)!
#   Let's test this exact skeleton right now!

rng = random.Random(263)
T = [2, 5, 8]
X = [1, 6, 9]
Y = [3, 7]

for trial in range(15000):
    adj = [set() for _ in range(10)]
    # hub 4 -> T
    adj[4].update(T)
    # X -> T (1-to-1)
    for i in range(3):
        adj[X[i]].add(T[i])
    # T -> 0 (or T -> Y)
    for t in T:
        adj[t].add(0)
        if rng.random() < 0.3:
            adj[t].add(rng.choice(Y))
    # 0 -> X (or subset)
    for x in X:
        if rng.random() < 0.7:
            adj[0].add(x)
    # Prevent any single vertex from having 4 AND >=2 of X in its A_v:
    # So any vertex v with v -> 4 (i.e. v in X union Y) can have at most 1 out-neighbor in X (including itself)!
    # Let X -> 4 and Y -> 4 (so 4 is heavily Case-1 starved!)
    for u in X + Y:
        if rng.random() < 0.8:
            adj[u].add(4)
    # Arcs among {0} union X union Y (respecting: if u->4, |A_u cap X| <= 1)
    pool = [0] + X + Y
    for u in pool:
        for v in pool:
            if u == v:
                continue
            if u == 0 and v in X:
                continue
            if rng.random() < 0.35:
                # check if adding u->v violates |A_u cap X| <= 1 when 4 in adj[u]
                if 4 in adj[u] and v in X:
                    cur_x = (adj[u] | {u}) & set(X)
                    if len(cur_x | {v}) >= 2:
                        continue
                adj[u].add(v)
    if not (is_sf(10, adj) and is_sink_free(10, adj) and is_sc(10, adj)):
        continue
    if not is_indep_qk(10, adj, {0, 4}):
        continue
    pure, both = get_L_pure_and_seed(10, adj)
    if all(len(closed_out(adj, Q) & set(T)) <= 1 for Q in both):
        tb, mub, wb, lamb = solve_fsp_lp(10, adj, both)
        if tb is not None and tb < Fraction(1, 2):
            tplus, _, _, _ = solve_fsp_lp(10, adj, sorted(set(both) | {(0, 4)}))
            all10 = all_indep_qks(10, adj)
            tall, _, _, _ = solve_fsp_lp(10, adj, all10)
            print(f"FOUND W10_PureSeed (trial {trial})! ori={is_oriented(10, adj)}")
            print(f"  t_both={tb}, t_plus_04={tplus}, t_all={tall}, #both={len(both)}, #all={len(all10)}")
            print(f"  dual_w={wb}, lam={lamb}")
            print("  adj=", [(u, sorted(adj[u])) for u in range(10)])
            if tb == Fraction(1, 3) and tplus >= Fraction(1, 2) and tall == Fraction(1, 1):
                break
else:
    print("Finished 15k trials")
