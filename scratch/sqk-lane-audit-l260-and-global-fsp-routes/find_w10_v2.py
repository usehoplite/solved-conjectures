from fractions import Fraction
import random
import sys
sys.path.insert(0, 'scratch/sqk-lane-audit-l260-and-global-fsp-routes')
from test_t1 import (
    in_adj, is_sf, is_sink_free, is_oriented, is_sc, compute_ASU,
    closed_out, is_indep_qk, all_indep_qks, solve_fsp_lp,
    get_L_pure_and_seed
)

rng = random.Random(2630)

# Direct construction + targeted search for W10_PureSeed:
# 10 vertices:
#   T = [2, 5, 8] (independent!)
#   hub = 4 -> T
#   Let's try:
#   (A) X = [1, 6, 9] is C_3 (1->6->9->1) with 1->2, 6->5, 9->8, and X -> 4
#   (B) Also try X = [1, 3, 7] or [0, 3, 6] with 2->0, 5->3, 8->6
#   (C) Also try: NO extra in-neighbors on T except from 4 and ONE other vertex? No, if 2 vertices hit all of T, S_v could hit T.
#   Wait: what if 4 -> {2, 5, 8}, and 2->3, 5->6, 8->9, and {0, 1, 3, 6, 7, 9} has digons?
#   Let's test BOTH:
#   - Mode 1: X=[1,6,9] C3, 1->2, 6->5, 9->8, X->4, {2,5,8} -> {0} or {3,7,0}
#   - Mode 2: 3-fold symmetric on 3 triples (0,1,2), (3,4,5)? No, 4 is hub and {0,4} is a QK!
#   Wait: why {0, 4} and {2, 5, 8}?
#   Look at the remaining 5 vertices: {1, 3, 6, 7, 9}!
#   What if the 3-fold symmetry is on {(0,1,2), (3,4,5), (6,7,8)} + 9, EXCEPT 4 is NOT symmetric with 1,7?
#   OR what if we just hill-climb on 10 vertices starting from W7_Pure + 3 vertices (7, 8, 9) to minimize t_both?!

# First, let's test Mode 1 (C3 blocker) quickly
T = [2, 5, 8]
X = [1, 6, 9]
Y = [0, 3, 7]

found = None
for trial in range(10000):
    adj = [set() for _ in range(10)]
    adj[4].update(T)
    # X is C3
    for i in range(3):
        adj[X[i]].add(X[(i + 1) % 3])
        adj[X[i]].add(T[i])
        if rng.random() < 0.8:
            adj[X[i]].add(4)
    # T -> subset of Y
    for i in range(3):
        if rng.random() < 0.5:
            adj[T[i]].add(0)
        else:
            adj[T[i]].add(Y[i])
    # Y -> X, Y -> Y, Y -> 4 (not 0 -> 4)
    for u in Y:
        if u != 0 and rng.random() < 0.7:
            adj[u].add(4)
        for v in X + Y:
            if u != v and rng.random() < 0.4:
                adj[u].add(v)
    for u in X:
        for v in Y:
            if rng.random() < 0.3:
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
            print(f"FOUND W10_PureSeed (Mode 1, trial {trial})! ori={is_oriented(10, adj)}")
            print(f"  t_both={tb}, t_plus_04={tplus}, t_all={tall}")
            print(f"  dual_w={wb}, lam={lamb}")
            print("  adj=", [(u, sorted(adj[u])) for u in range(10)])
            found = adj
            break

if not found:
    print("Mode 1 did not hit; trying hill-climb from W7_Pure + 3 vertices (n=10)...")
    # Start with W7_Pure on {0, 1, 2, 3, 4, 5, 6} + 3 vertices {7, 8, 9}
    # Wait: relabel W7_Pure to: C3={0,1,3}, hub=4, T={2,5,8}, extra={6,7,9}
    # Maximize: 1 - max_{Q in both} |N^+[Q] cap T| / 3, or directly minimize max_{Q in both} |N^+[Q] cap T|!
    def badness(adj):
        if not (is_sf(10, adj) and is_sink_free(10, adj) and is_sc(10, adj)):
            return 1000
        _, both = get_L_pure_and_seed(10, adj)
        if not both:
            return 1000
        # count how many Q in both hit >= 2 of T={2,5,8}, plus max hit
        hits = [len(closed_out(adj, Q) & {2, 5, 8}) for Q in both]
        cnt2 = sum(1 for h in hits if h >= 2)
        return max(hits) * 100 + cnt2

    for restart in range(60):
        adj = [set() for _ in range(10)]
        # Base: hub 4 -> {2, 5, 8}, {2, 5, 8} -> {0}
        adj[4].update([2, 5, 8])
        for t in (2, 5, 8):
            adj[t].add(0)
        # C3 on {1, 6, 9} -> 4, plus 0 -> {1, 3, 7}
        adj[1].update([6, 4, 2])
        adj[6].update([9, 4, 5])
        adj[9].update([1, 4, 8])
        adj[0].update([1, 3, 7])
        adj[3].update([4, 6])
        adj[7].update([4, 9])
        # random perturbation
        for _ in range(rng.randint(0, 6)):
            u, v = rng.randrange(10), rng.randrange(10)
            if u != v and not (u in (2,5,8) and v in (2,5,8)) and not (u == 4 and v == 0) and not (u == 0 and v == 4):
                if v in adj[u]: adj[u].remove(v)
                else: adj[u].add(v)
        cur = badness(adj)
        for step in range(250):
            if cur <= 100:
                break
            u, v = rng.randrange(10), rng.randrange(10)
            if u == v or (u in (2,5,8) and v in (2,5,8)) or (u == 4 and v in (2,5,8)):
                continue
            if v in adj[u]:
                adj[u].remove(v)
                nb = badness(adj)
                if nb <= cur or rng.random() < 0.03:
                    cur = nb
                else:
                    adj[u].add(v)
            else:
                adj[u].add(v)
                nb = badness(adj)
                if nb <= cur or rng.random() < 0.03:
                    cur = nb
                else:
                    adj[u].remove(v)
        if cur <= 100:
            pure, both = get_L_pure_and_seed(10, adj)
            tb, mub, wb, lamb = solve_fsp_lp(10, adj, both)
            if tb is not None and tb < Fraction(1, 2):
                all10 = all_indep_qks(10, adj)
                tall, _, _, _ = solve_fsp_lp(10, adj, all10)
                qk04 = is_indep_qk(10, adj, {0, 4})
                print(f"HILL-CLIMB FOUND W10_PureSeed (restart {restart})! ori={is_oriented(10, adj)}, qk04={qk04}")
                print(f"  t_both={tb}, t_all={tall}, dual_w={wb}, lam={lamb}")
                print("  adj=", [(u, sorted(adj[u])) for u in range(10)])
                # find a 2-vertex QK containing 4 that rescues it
                for Q in all10:
                    if len(Q) == 2 and 4 in Q:
                        tp, _, _, _ = solve_fsp_lp(10, adj, sorted(set(both) | {Q}))
                        if tp >= Fraction(1, 2):
                            print(f"  rescued by {Q} to t*={tp}")
                            break
                found = adj
                break
    if not found:
        print("Hill-climb did not hit <=100 in 60 restarts")
