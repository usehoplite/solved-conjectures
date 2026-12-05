from collections import deque
from fractions import Fraction
import random
import sys
sys.path.insert(0, 'scratch/sqk-lane-audit-l260-and-global-fsp-routes')
from test_t1 import (
    in_adj, is_sf, is_sink_free, is_oriented, is_sc, compute_ASU,
    closed_out, is_indep_qk, all_indep_qks, solve_fsp_lp,
    get_L_pure_and_seed, lift_from_B
)

rng = random.Random(2026)

# 1. Hill-climb C9_fd: 9v SC sink-free SF with min_u (f(u) - d^+(u)) >= 0
print("=== Finding C9_fd ===")
def score_fd(n, adj):
    if not (is_sf(n, adj) and is_sink_free(n, adj) and is_sc(n, adj)):
        return -1000
    radj = in_adj(n, adj)
    vals = [compute_ASU(n, adj, u, radj)[3] - len(adj[u]) for u in range(n)]
    return min(vals) * 100 + sum(min(0, x) for x in vals) * 10 + sum(vals)

best_c9 = None
for restart in range(200):
    n = 9
    adj = [set() for _ in range(n)]
    for u in range(n):
        adj[u].add((u + 1) % n)
    for _ in range(rng.randint(2, 12)):
        u, v = rng.randrange(n), rng.randrange(n)
        if u != v:
            adj[u].add(v)
    cur = score_fd(n, adj)
    for step in range(400):
        u, v = rng.randrange(n), rng.randrange(n)
        if u == v:
            continue
        if v in adj[u]:
            adj[u].remove(v)
            ns = score_fd(n, adj)
            if ns >= cur or rng.random() < 0.05:
                cur = ns
            else:
                adj[u].add(v)
        else:
            adj[u].add(v)
            ns = score_fd(n, adj)
            if ns >= cur or rng.random() < 0.05:
                cur = ns
            else:
                adj[u].remove(v)
        if cur >= 0:
            best_c9 = [set(s) for s in adj]
            break
    if best_c9:
        break

if best_c9:
    radj = in_adj(9, best_c9)
    print("FOUND C9_fd! ori=", is_oriented(9, best_c9), "SC=", is_sc(9, best_c9))
    for u in range(9):
        A, S, U, f = compute_ASU(9, best_c9, u, radj)
        print(f"  u={u}: N+={sorted(best_c9[u])}, d+={len(best_c9[u])}, |S|={len(S)}, |U|={len(U)}, f={f}, f-d+={f-len(best_c9[u])}")
else:
    print("C9_fd not found yet")

# 2. Construct/find W7_Pure: 7v ori SC sink-free SF with L-Pure t* = 1/3 < 1/2
# Structural template: {4, 5, 6} independent!
# Hub 0 (or 3) -> {4, 5, 6} (or 0->1->4, etc.) and 4,5,6 -> {0,1,2,3}
print("\n=== Finding W7_Pure ===")
w7_found = None
for trial in range(15000):
    n = 7
    adj = [set() for _ in range(n)]
    # Make {4,5,6} independent
    # Inside {0,1,2,3}: oriented
    for u in range(4):
        for v in range(u + 1, 4):
            r = rng.random()
            if r < 0.4:
                adj[u].add(v)
            elif r < 0.8:
                adj[v].add(u)
    # Hub 3 -> 4,5,6 (or random oriented between {0,1,2,3} and {4,5,6})
    adj[3].update([4, 5, 6])
    for u in range(3):
        for w in (4, 5, 6):
            r = rng.random()
            if r < 0.25:
                adj[u].add(w)
            elif r < 0.75:
                adj[w].add(u)
    if not (is_sf(n, adj) and is_sink_free(n, adj) and is_sc(n, adj) and is_oriented(n, adj)):
        continue
    pure, both = get_L_pure_and_seed(n, adj)
    # Quick check before LP: does every Q in pure hit at most 1 of {4,5,6}?
    if all(len(closed_out(adj, Q) & {4, 5, 6}) <= 1 for Q in pure):
        t_p, mu_p, w_p, lam_p = solve_fsp_lp(n, adj, pure)
        if t_p is not None and t_p < Fraction(1, 2):
            t_b, _, _, _ = solve_fsp_lp(n, adj, both)
            all_qks = all_indep_qks(n, adj)
            t_all, _, _, _ = solve_fsp_lp(n, adj, all_qks)
            print(f"FOUND W7_Pure! t_pure={t_p}, t_both={t_b}, t_all={t_all}")
            print("  dual_w=", w_p, "lam=", lam_p)
            print("  adj:", [(u, sorted(adj[u])) for u in range(n)])
            print("  pure QKs:", pure)
            w7_found = adj
            if t_p == Fraction(1, 3) and t_b >= Fraction(1, 2):
                break

# 3. Construct/find W10_PureSeed: 10v SC sink-free SF with L-Pure + L-Seed-S_v t* < 1/2
# Structural template: independent set T = {2, 5, 8}, hub 4 -> {2, 5, 8},
# plus a 3-cycle or gadgets around {0,1,3,6,7,9} where hub 4 is Case-1 starved
# and {2,5,8} are NOT in S_v for any v!
print("\n=== Finding W10_PureSeed ===")
w10_found = None
T = {2, 5, 8}
for trial in range(15000):
    n = 10
    adj = [set() for _ in range(n)]
    # Build 3 symmetric triples (0,1,2), (3,4,5)? No, 4 is hub!
    # Suppose 4 -> {2, 5, 8}, and every t in {2,5,8} has an in-neighbor from {1, 6, 9} too (so t not in S_v unless 4 in A_v!)
    # Wait: if {0, 4} is an independent QK, then 0 and 4 are non-adjacent, and {0, 4} 2-covers all 10 vertices!
    # Let 4 -> {2, 5, 8}, and 0 -> {1, 3, 6, 7, 9}? No, let's test structured random around hub 4 and independent {2,5,8}!
    # Give 4 out-neighbors {2, 5, 8} (and maybe one more)
    adj[4].update([2, 5, 8])
    # Give 2, 5, 8 in-neighbors from 3 distinct vertices, e.g. 1->2, 3->5, 7->8 (so no single v!=4 hits 2 of {2,5,8})
    # Wait: if 4 -> {2,5,8} and 1->2, 3->5, 7->8, then S_v cannot contain >=2 of {2,5,8} unless 4 in A_v!
    # And if 4 in A_v, then {2,5,8} are in S_v ONLY IF {1,3,7} are also in A_v!
    # If {1,3,7} are NOT all in A_v (e.g. v->4 doesn't hit {1,3,7}), then {2,5,8} are NOT in S_v!
    # Also make a 3-cycle (1->3->7->1) or (0->1, etc.) hitting N^-(4) so Case 1 starves 4!
    other = [0, 1, 3, 6, 7, 9]
    # Ensure 4 has in-neighbors from a cycle in other
    # Say 0 -> 1 -> 6 -> 9 -> 0? Wait: {0,4} is a QK, so 0 not adjacent to 4!
    adj[1].add(2); adj[3].add(5); adj[7].add(8)
    # 2, 5, 8 -> some vertices in other (not 4, or maybe to 0)
    for t, src in [(2, 1), (5, 3), (8, 7)]:
        adj[t].add(rng.choice([0, 6, 9]))
        if rng.random() < 0.5:
            adj[t].add(rng.choice([1, 3, 7]))
    # Random arcs among other and into 4 (excluding 0<->4)
    for u in other:
        if u != 0 and rng.random() < 0.6:
            adj[u].add(4)
        for v in other:
            if u != v and rng.random() < 0.35:
                adj[u].add(v)
    if not (is_sf(n, adj) and is_sink_free(n, adj) and is_sc(n, adj)):
        continue
    if not is_indep_qk(n, adj, {0, 4}):
        continue
    pure, both = get_L_pure_and_seed(n, adj)
    if all(len(closed_out(adj, Q) & T) <= 1 for Q in both):
        t_b, mu_b, w_b, lam_b = solve_fsp_lp(n, adj, both)
        if t_b is not None and t_b < Fraction(1, 2):
            t_plus, _, _, _ = solve_fsp_lp(n, adj, sorted(set(both) | {(0, 4)}))
            all_qks = all_indep_qks(n, adj)
            t_all, _, _, _ = solve_fsp_lp(n, adj, all_qks)
            print(f"FOUND W10_PureSeed! t_both={t_b}, t_plus_04={t_plus}, t_all={t_all}")
            print("  dual_w=", w_b, "lam=", lam_b)
            print("  adj:", [(u, sorted(adj[u])) for u in range(n)])
            w10_found = adj
            break
if not w10_found:
    print("W10_PureSeed not found in 15k trials")
