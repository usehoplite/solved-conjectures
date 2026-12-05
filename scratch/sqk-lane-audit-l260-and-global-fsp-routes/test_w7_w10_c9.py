from fractions import Fraction
import random
import sys
sys.path.insert(0, 'scratch/sqk-lane-audit-l260-and-global-fsp-routes')
from test_t1 import (
    in_adj, is_sf, is_sink_free, is_oriented, is_sc, compute_ASU,
    closed_out, is_indep_qk, all_indep_qks, solve_fsp_lp,
    get_L_pure_and_seed, nif_peel
)

# 1. Verify our first-principles W7_Pure!
# 0->2->3->0, {0,2,3}->1, 1->{4,5,6}, {4,5,6}->0
# Relabel so 0->1->2->0, {0,1,2}->3, 3->{4,5,6}, {4,5,6}->0
adj_w7 = [
    {1, 3},     # 0
    {2, 3},     # 1
    {0, 3},     # 2
    {4, 5, 6},  # 3
    {0},        # 4
    {0},        # 5
    {0},        # 6
]
print("=== W7_Pure ===")
print("SF:", is_sf(7, adj_w7), "sink_free:", is_sink_free(7, adj_w7),
      "ori:", is_oriented(7, adj_w7), "SC:", is_sc(7, adj_w7))
pure7, both7 = get_L_pure_and_seed(7, adj_w7)
tp7, mup7, wp7, lamp7 = solve_fsp_lp(7, adj_w7, pure7)
tb7, mub7, wb7, lamb7 = solve_fsp_lp(7, adj_w7, both7)
all7 = all_indep_qks(7, adj_w7)
ta7, _, _, _ = solve_fsp_lp(7, adj_w7, all7)
print(f"L-Pure: t*={tp7}, dual_w={wp7}, lam={lamp7}, QKs={pure7}")
print(f"L-Pure+Seed: t*={tb7}, QKs={both7}")
print(f"Full FSP: t*={ta7} (#QKs={len(all7)})")

# 2. Construct W10_PureSeed!
# Idea: Take hub 4 -> {2, 5, 8} (independent set T = {2, 5, 8}).
# We want hub 4 Case-1 starved (so N^-(4) contains a SF cycle, e.g., {1, 3, 6} or {1, 3, 7} or {1, 6, 9})
# AND {2, 5, 8} NEVER in S_v for any v (or at most 1 of {2, 5, 8} in S_v for any v),
# AND when NIF peeling runs on D - A_v or D - B_2, {2, 5, 8} drop into W \ W_bad instead of R!
# AND {0, 4} is a 2-vertex independent QK!
# Let's build a 3-cycle {1, 6, 9} -> 4, plus 0 -> {1, 6, 9} (or {1, 3, 7})?
# Wait: if 3-cycle is {1, 3, 6} (or {1, 6, 9}) -> 4, AND 4 -> {2, 5, 8}:
# To block S_v from containing >=2 of {2, 5, 8}:
# Give 2, 5, 8 extra in-neighbors from 3 distinct vertices, say 3->2, 7->5, 9->8, where {3, 7, 9} is a 3-cycle!
# Wait: if 0 -> {3, 7, 9}, then {0, 4} 2-covers everything if {3, 7, 9} -> {1, 6}?
# Let's test! Vertices:
#   0: partner of hub 4 in QK {0, 4}
#   4: hub -> {2, 5, 8}
#   T = {2, 5, 8}: independent target set
#   B = {1, 6, 9} (3-cycle 1->6->9->1) -> 4 (starves 4 in Case 1!)
#   C = {3, 7} (2 vertices remaining! Wait: 10 = 1(0) + 1(4) + 3(2,5,8) + 3(1,6,9) + 2(3,7)!)
# OR 3-symmetric: 3 groups of 3 = {0,1,2}, {3,4,5}, {6,7,8} + vertex 9? No, 4 is hub!
# Wait: 3 groups of 3 = {1, 2, 3}, {6, 5, 7}, {9, 8, 0} + hub 4!
# Let's test a 3-fold symmetric 10-vertex graph around hub 4!
# Triples: (0, 1, 2), (3, 6, 5), (7, 9, 8) + hub 4!
# Let A = [0, 3, 7], B = [1, 6, 9], T = [2, 5, 8], hub = 4!
# Check:
#   hub 4 -> T = {2, 5, 8}
#   T -> A (e.g. 2->0, 5->3, 8->7) or T -> 0!
#   If 4 -> {2, 5, 8} and {2, 5, 8} -> 0: then 4 doesn't reach B or A\{0} in 2 steps (so 4 is NOT a king!).
#   Let A = {0, 3, 7} be a 3-cycle? Or B = {1, 6, 9} be a 3-cycle -> 4!
print("\n=== Testing structured W10_PureSeed ===")
A_set = [0, 3, 7]
B_set = [1, 6, 9]
T_set = [2, 5, 8]
h = 4
rng = random.Random(777)
found_w10 = None
for trial in range(20000):
    adj = [set() for _ in range(10)]
    # hub 4 -> T
    adj[h].update(T_set)
    # B = 3-cycle -> 4 (starves 4!)
    for i in range(3):
        adj[B_set[i]].add(B_set[(i + 1) % 3])
        adj[B_set[i]].add(h)
    # Each t_i in T has in-neighbor from b_i or a_i (3-fold symmetric or random)
    # Try 3-fold symmetric on (A_set, B_set, T_set) plus optional arcs
    mode = trial % 4
    if mode == 0:
        # 3-fold symmetric
        # T_i -> subset of A, B
        t_to_a = [k for k in range(3) if rng.random() < 0.4]
        t_to_b = [k for k in range(3) if rng.random() < 0.3]
        a_to_b = [k for k in range(3) if rng.random() < 0.5]
        a_to_t = [k for k in range(3) if rng.random() < 0.4]
        a_to_a = [k for k in (1, 2) if rng.random() < 0.4]
        b_to_a = [k for k in range(3) if rng.random() < 0.4]
        b_to_t = [k for k in range(3) if rng.random() < 0.4]
        for i in range(3):
            for k in t_to_a: adj[T_set[i]].add(A_set[(i + k) % 3])
            for k in t_to_b: adj[T_set[i]].add(B_set[(i + k) % 3])
            for k in a_to_b: adj[A_set[i]].add(B_set[(i + k) % 3])
            for k in a_to_t: adj[A_set[i]].add(T_set[(i + k) % 3])
            for k in a_to_a: adj[A_set[i]].add(A_set[(i + k) % 3])
            for k in b_to_a: adj[B_set[i]].add(A_set[(i + k) % 3])
            for k in b_to_t: adj[B_set[i]].add(T_set[(i + k) % 3])
    else:
        # Asymmetric: T -> {0}, B -> T (1-to-1) or A -> T (1-to-1)
        for i in range(3):
            adj[T_set[i]].add(0)
            if rng.random() < 0.5:
                adj[B_set[i]].add(T_set[i])
            else:
                adj[A_set[i]].add(T_set[i])
        # random arcs among A union B (no arcs between 0 and 4)
        for u in A_set + B_set:
            for v in A_set + B_set:
                if u != v and rng.random() < 0.35:
                    adj[u].add(v)
            if u != 0 and rng.random() < 0.3:
                adj[u].add(h)
    if not (is_sf(10, adj) and is_sink_free(10, adj) and is_sc(10, adj)):
        continue
    if not is_indep_qk(10, adj, {0, 4}):
        continue
    pure, both = get_L_pure_and_seed(10, adj)
    if all(len(closed_out(adj, Q) & set(T_set)) <= 1 for Q in both):
        tb, mub, wb, lamb = solve_fsp_lp(10, adj, both)
        if tb is not None and tb < Fraction(1, 2):
            tplus, _, _, _ = solve_fsp_lp(10, adj, sorted(set(both) | {(0, 4)}))
            all10 = all_indep_qks(10, adj)
            tall, _, _, _ = solve_fsp_lp(10, adj, all10)
            print(f"FOUND W10_PureSeed (trial {trial}, mode {mode})! ori={is_oriented(10, adj)}")
            print(f"  t_both={tb}, t_plus_04={tplus}, t_all={tall}")
            print(f"  dual_w={wb}, lam={lamb}")
            print("  adj=", [(u, sorted(adj[u])) for u in range(10)])
            found_w10 = adj
            break
if not found_w10:
    print("W10_PureSeed not found in 20k trials")

# 3. Search C9_fd with general digons allowed (e.g. blowing up C3 or hub-spoke)
# Wait: let's test if C9_fd has a vertex with d^+(u) >= 3 or digons!
# Let's check 3-fold symmetric with d^+ in {1, 2, 3} randomly, AND check why d^+ <= 2 had 0 hits!
print("\n=== Searching C9_fd (allowing d+ up to 4 and digons) ===")
found_c9 = None
for trial in range(50000):
    n = 9
    adj = [set() for _ in range(n)]
    # 3-fold symmetric
    for i in range(3):
        cands = [(ds, j) for ds in range(3) for j in range(3) if not (ds == 0 and j == i)]
        k = rng.choice([1, 2, 3, 4])
        for ds, j in rng.sample(cands, k):
            for r in range(3):
                adj[3*r + i].add(3*((r + ds) % 3) + j)
    radj = in_adj(n, adj)
    if not all(radj[i] for i in range(3)):
        continue
    if all(compute_ASU(n, adj, i, radj)[3] >= len(adj[i]) for i in range(3)):
        if is_sc(n, adj):
            print(f"FOUND 3-sym C9_fd! ori={is_oriented(n, adj)}")
            for u in range(9):
                A, S, U, f = compute_ASU(n, adj, u, radj)
                print(f"  u={u}: N+={sorted(adj[u])}, d+={len(adj[u])}, |S|={len(S)}, |U|={len(U)}, f={f}")
            found_c9 = adj
            break
if not found_c9:
    print("Still no 3-sym C9_fd in 50k trials.")
