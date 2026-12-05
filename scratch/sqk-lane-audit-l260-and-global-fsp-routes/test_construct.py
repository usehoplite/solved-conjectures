from fractions import Fraction
import itertools
import sys
sys.path.insert(0, 'scratch/sqk-lane-audit-l260-and-global-fsp-routes')
from test_t1 import (
    in_adj, is_sf, is_sink_free, is_oriented, is_sc, compute_ASU,
    closed_out, is_indep_qk, all_indep_qks, solve_fsp_lp,
    get_L_pure_and_seed, nif_peel
)

# 1. Test W7_Pure: 0->1->2->0, {0,1,2}->3, 3->{4,5,6}, plus oriented arcs from {4,5,6} to {0,1,2}
print("=== Testing W7_Pure candidates ===")
found_w7 = None
# For each of 4,5,6, choose a nonempty subset of {0,1,2} as out-neighbors (3-fold symmetric or general)
# Try 3-fold symmetric first: 4 -> S (subset of {0,1,2}), 5 -> S+1, 6 -> S+2
for mask in range(1, 8):
    S4 = [i for i in range(3) if (mask >> i) & 1]
    for extra_in_mask in range(8):
        # also allow oriented arcs from {0,1,2} to {4,5,6} where reverse not present
        adj = [set() for _ in range(7)]
        for i in range(3):
            adj[i].add((i + 1) % 3)
            adj[i].add(3)
            adj[3].add(4 + i)
            for s in S4:
                adj[4 + i].add((i + s) % 3)
            for j in range(3):
                if (extra_in_mask >> j) & 1:
                    target = 4 + ((i + j) % 3)
                    if i not in adj[target]:
                        adj[i].add(target)
        if not (is_sf(7, adj) and is_sink_free(7, adj) and is_sc(7, adj) and is_oriented(7, adj)):
            continue
        pure, both = get_L_pure_and_seed(7, adj)
        t_p, mu_p, w_p, lam_p = solve_fsp_lp(7, adj, pure)
        if t_p is not None and t_p < Fraction(1, 2):
            t_b, _, _, _ = solve_fsp_lp(7, adj, both)
            all_qks = all_indep_qks(7, adj)
            t_all, _, _, _ = solve_fsp_lp(7, adj, all_qks)
            print(f"FOUND W7_Pure! S4={S4}, extra={extra_in_mask}: t_pure={t_p}, t_both={t_b}, t_all={t_all}")
            print("  dual_w=", w_p, "lam=", lam_p)
            print("  adj=", [(u, sorted(adj[u])) for u in range(7)])
            print("  pure QKs:", pure)
            found_w7 = adj
            if t_p == Fraction(1, 3) and t_b == Fraction(5, 6):
                break
    if found_w7:
        break

# 2. Test W10_PureSeed:
# 3-fold symmetric around hub 4? Wait: dual w = (0, 0, 1/3, 0, 0, 1/3, 0, 0, 1/3, 0)!
# Vertices 0..9: {2, 5, 8} is the 3-fold independent set!
# Notice indices: (0, 1, 2), (3, 4, 5), (6, 7, 8), plus 9? No, 4 is the hub!
# Wait: 0, 1, 2; 3, 4, 5; 6, 7, 8; 9 -> {0,4} is a 2-vertex QK!
# Let's test a 3-fold symmetric 10-vertex graph with:
#   hub h = 4 -> {2, 5, 8}
#   outer vertex 0 (non-adjacent to 4, {0, 4} is a QK!)
#   3 pairs (a_i, b_i) for i=0,1,2: say (1, 2), (3, 5), (7, 8)? No, 10 - 1(hub 4) - 1(vertex 0) - 3(T={2,5,8}) = 5 vertices {1,3,6,7,9}!
# Wait: why would {0, 4} be a QK? Because 0 and 4 together 2-cover all 10 vertices!
# What if we take our W7_Pure (7 vertices) and add 3 vertices to block L-Seed-S_v(3) from seeding {4,5,6}?!
# WAIT A SECOND!
# In W7_Pure, WHY did L-Seed-S_v restore t* from 1/3 to 5/6?
# Because for v = 0, 1, 2, or 3, S_v = {4, 5, 6} (or a subset of size >= 2)!
# If we add an extra in-neighbor to EACH of 4, 5, 6 from 3 NEW vertices (say 7, 8, 9), so {4,5,6} is NO LONGER in S_v for any v!
# Let's test that! Take W7_Pure (if found) and add 3 vertices!
if found_w7:
    print("\n=== Testing W10_PureSeed from W7_Pure + 3 blockers ===")
    # Relabel W7_Pure: C3 = {0, 3, 6} (or {1, 6, 9}), hub = 4, T = {2, 5, 8}
    # Wait: in W7_Pure, check which v had S_v hitting >= 2 of {4, 5, 6}
    radj7 = in_adj(7, found_w7)
    for v in range(7):
        A, S, U, f = compute_ASU(7, found_w7, v, radj7)
        print(f"  W7 v={v}: A={sorted(A)}, S={sorted(S)}, U={sorted(U)}, f={f}")

# 3. Test C9_fd: 9v SC sink-free SF with f(u) >= d^+(u) for all u.
# Wait: what if C9_fd is a 3-cycle of K_2 (digons) + 3 vertices, or 3-fold symmetric with digons?
# Let's check ALL 3-fold symmetric 9-vertex digraphs with d^+ <= 2 (exact enumeration, fast!)
print("\n=== Exact search for 3-fold symmetric C9_fd (all ds in {0,1,2}, d+ in {1,2}) ===")
# Each of i in {0,1,2} picks 1 or 2 out-neighbors from 8 possibilities: C(8,1)+C(8,2) = 8 + 28 = 36 choices!
# 36^3 = 46,656 total graphs! That takes ~1 second!
choices = []
for i in range(3):
    cands = [(ds, j) for ds in range(3) for j in range(3) if not (ds == 0 and j == i)]
    ch = []
    for k in (1, 2):
        for comb in itertools.combinations(cands, k):
            ch.append(comb)
    choices.append(ch)

found_c9 = None
count_checked = 0
for c0 in choices[0]:
    for c1 in choices[1]:
        for c2 in choices[2]:
            count_checked += 1
            adj = [set() for _ in range(9)]
            for i, comb in enumerate((c0, c1, c2)):
                for ds, j in comb:
                    for r in range(3):
                        adj[3*r + i].add(3*((r + ds) % 3) + j)
            radj = in_adj(9, adj)
            if not all(radj[i] for i in range(3)):
                continue
            ok = True
            for i in range(3):
                if compute_ASU(9, adj, i, radj)[3] < len(adj[i]):
                    ok = False
                    break
            if ok and is_sc(9, adj):
                print(f"FOUND 3-sym C9_fd (after {count_checked})! ori={is_oriented(9, adj)}")
                for u in range(9):
                    A, S, U, f = compute_ASU(9, adj, u, radj)
                    print(f"  u={u}: N+={sorted(adj[u])}, d+={len(adj[u])}, |S|={len(S)}, |U|={len(U)}, f={f}")
                found_c9 = adj
                break
        if found_c9:
            break
    if found_c9:
        break
if not found_c9:
    print(f"None found in all {count_checked} 3-sym graphs with d+ <= 2.")
