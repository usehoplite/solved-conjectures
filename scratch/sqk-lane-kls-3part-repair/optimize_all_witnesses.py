#!/usr/bin/env python3
"""
Optimize and verify:
1. 4-colorable (hence 5-colorable, 3-KP, chi_vec<=3) 3-part KLS-peeling refutation.
2. Oriented (0-digon) chi_vec<=3 3-part KLS-peeling refutation.
3. Oriented (0-digon) 5-colorable chi_vec<=3 3-part KLS-peeling refutation!
4. Single-B obstructions at n=25 (fixed B), n=43 (max-size acyclic B), and n=61 (UNIQUE max-size acyclic B)
   under the repaired Q(W) construction!
"""
from collections import deque
from itertools import combinations

from search_and_optimize import (
    is_acyclic, unique_acyclic_kernel, all_qks, verify_qk,
    is_k_colorable, count_digons, kls_peel_analysis,
    test_5col_3part, test_oriented_3part,
)

# 1. Optimize 4-colorable 3-part KLS-peeling refutation
# Core = 18 vertices, R0 = 2, Y = 10, U = 6
# K1 = 2 + 2*M3, need 2*(2 + 2*M3) > 18 + S + 3*M3 => S < M3 - 14
# min_QW = 3 + S + loss (since rp_i stays in R1!), wait: check whether rp_i stays in R1:
# In test_5col_3part at (26,26,13,51), M3=65, loss=78, S=51: 3 + 51 + 78 = 132! YES!
# Need 2*(3 + S + loss) > 18 + S + 3*M3 => S > 3*M3 - 2*loss + 12
best_4col = None
for xa in range(1, 45):
    for xb in range(xa, xa + 6):
        for xc in range(max(1, xa // 2 - 2), xa // 2 + 3):
            M3 = xa + xb + xc
            max_S = M3 - 15
            if max_S < 0:
                continue
            loss = min(xa+xb+3*xc, 2*xa+xb+xc, 2*xb+2*xc, 3*xa+xb, xa+2*xb, 3*xb+xc)
            min_S = 3*M3 - 2*loss + 13
            if min_S <= max_S:
                S = max(0, min_S)
                n_tot = 18 + S + 3*M3
                if best_4col is None or n_tot < best_4col[0]:
                    best_4col = (n_tot, xa, xb, xc, S)

print("=== Best 4-COLORABLE (hence 5-col, 3-KP, chi_vec<=3) 3-part KLS-peeling refutation ===")
if best_4col:
    n_tot, xa, xb, xc, S = best_4col
    ok, _ = test_5col_3part(xa, xb, xc, S, verbose=True)
    print(f"Verified 4-COL ALL THREE PARTS FAIL: {ok} with (xa={xa}, xb={xb}, xc={xc}, S={S})")

# 2. Can we make an ORIENTED (0-digon) 5-colorable 3-part KLS-peeling refutation?
# In test_5col_3part, the ONLY digons were:
#   rp_i <-> rp_j (3 digons) and rp_i <-> r_j (6 digons).
# Replace {rp_i} by {rp_i, rpp_i} with C_4 between {rp_i, rpp_i} and {rp_j, rpp_j},
# and rp_i -> r_j (no r_j -> rp_i! Wait: r_j only needs to be blocked from B_i,
# OR r_j CAN be absorbed into B_i! Wait: if r_j is absorbed into B_i, rp_i -> r_j puts r_j in Y^(i)!
# Does r_j -> a_j, b_j, c_j create a cycle in B_i? NO, a_j, b_j, c_j are NOT in B_i!
# Does r_j -> y_j create a cycle in B_i? NO, y_j -> b_i -> (nothing to r_j)!
# Does r_j -> anything else in B_i? NO!!
# WAIT A SECOND!! Check if r_j can just be absorbed into B_i with ZERO back-arcs from r_j to rp_i!!
# And for rp_0, rp_1, rp_2: use a C_3 (rp_0 -> rp_1 -> rp_2 -> rp_0) + 1 extra root rpp_i with C_4!
def test_oriented_5col_3part(xa, xb, xc, S, verbose=False):
    # Core per part i: r_i, rp_i, rpp_i, w_i, q_i, y_i, a_i, b_i, c_i (9 per part = 27 core)
    # r_0, r_1, r_2: independent (color 0)
    # a_i, b_i, c_i: ONLY adjacent to r_0, r_1, r_2 (color 0), y_j (put y_i in color 4), and each other (colors 1, 2, 3)!
    # rp_i, rpp_i: ONLY adjacent to each other, r_j, w_j, q_j (NOT a,b,c, NOT y)!
    # So {rp, rpp, w, q} only needs colors {1, 2, 3, 4} (avoiding color 0 of r_i)!
    idx = {}
    cur = 0
    for i in range(3):
        for name in ['r', 'rp', 'rpp', 'w', 'q', 'y', 'a', 'b', 'c']:
            idx[(name, i)] = cur
            cur += 1
    core_n = cur
    s_list = [S // 3, (S + 1) // 3, (S + 2) // 3]
    sinks = {}
    for i in range(3):
        counts = {'y': s_list[i], 'a': xa, 'b': xb, 'c': xc}
        for name in ['y', 'a', 'b', 'c']:
            sinks[(name, i)] = list(range(cur, cur + counts[name]))
            cur += counts[name]
    n = cur
    adj = [set() for _ in range(n)]
    for i in range(3):
        ri, rpi, rppi, wi, qi, yi, ai, bi, ci = [idx[(x, i)] for x in ['r', 'rp', 'rpp', 'w', 'q', 'y', 'a', 'b', 'c']]
        # Inside V_i: r_i -> y_i, a_i, b_i, c_i; rp_i, rpp_i -> w_i, q_i; w_i -> q_i; a_i -> b_i
        adj[ri].update([yi, ai, bi, ci])
        adj[rpi].update([wi, qi])
        adj[rppi].update([wi, qi])
        adj[wi].add(qi)
        adj[ai].add(bi)
        for name in ['y', 'a', 'b', 'c']:
            for s in sinks[(name, i)]:
                adj[idx[(name, i)]].add(s)
        # C_4 between {rp_i, rpp_i} and {rp_j, rpp_j} for j = (i+1)%3
        j = (i + 1) % 3
        rpj, rppj = idx[('rp', j)], idx[('rpp', j)]
        adj[rpi].add(rpj)
        adj[rpj].add(rppi)
        adj[rppi].add(rppj)
        adj[rppj].add(rpi)
        for k in range(3):
            if k == i:
                continue
            rk, rpk, rppk, wk, qk, yk, ak, bk = [idx[(x, k)] for x in ['r', 'rp', 'rpp', 'w', 'q', 'y', 'a', 'b']]
            # rp_i -> r_k, w_k (puts r_k, w_k in Y^(i), 0 digons; r_k absorbed into B_i!)
            adj[rpi].update([rk, wk])
            # r_i -> y_k (puts y_k in Y^(i), 0 digons; y_k absorbed into B_i!)
            adj[ri].add(yk)
            # Block rpk, rppk from B_i via wi -> qi -> rpk, rppk -> wi
            adj[qi].update([rpk, rppk])
            adj[rpk].add(wi)
            adj[rppk].add(wi)
            # Block qk from B_i via rpi -> wi -> qk -> rpi
            adj[wi].add(qk)
            # Block bk from B_i via ri -> yi -> bk -> ri
            adj[yi].add(bk)
            # Disjoint C3s in U^(m)
            adj[bk].add(ci)
            adj[ci].add(ak)
            # Back-arcs U^(i) -> r_i (ONLY to r_i, NOT rp_i/rpp_i!)
            for name in ['a', 'b', 'c']:
                adj[idx[(name, k)]].add(ri)

    assert count_digons(n, adj) == 0, f"Has {count_digons(n, adj)} digons!"
    all_sinks = set(range(core_n, n))
    V_parts = [{idx[(x, i)] for x in ['r', 'rp', 'rpp', 'w', 'q', 'y', 'a', 'b', 'c']} for i in range(3)]
    B_parts = []
    for i in range(3):
        B = set(V_parts[i]) | all_sinks
        assert is_acyclic(n, adj, B)
        for v in range(n):
            if v not in B and is_acyclic(n, adj, B | {v}):
                B.add(v)
        B_parts.append(B)
    res = [kls_peel_analysis(n, adj, B_parts[i]) for i in range(3)]
    if verbose:
        print(f"ORIENTED 5-COL n={n} (floor={n//2}), digons={count_digons(n, adj)}, "
              f"4-col={is_k_colorable(core_n, adj, 4)}, 5-col={is_k_colorable(core_n, adj, 5)}, 6-col={is_k_colorable(core_n, adj, 6)}")
        for i, r in enumerate(res):
            print(f"  Part {i}: {r}")
    return all(r["maximal"] and min(r["len_K1"], r["min_QW"]) > n // 2 for r in res), n

print("\n=== Testing ORIENTED (0-digon) 5-COLORABLE 3-part chi_vec <= 3 ===")
ok_o5, n_o5 = test_oriented_5col_3part(36, 40, 18, 70, verbose=True)
print(f"Verified ORIENTED 5-COL ALL THREE PARTS FAIL: {ok_o5} at n={n_o5}")

# 3. Reconstruct Single-B Obstructions B2 (max-size acyclic B) and B3 (UNIQUE max-size acyclic B)
# Recall why B1 (n=25) was NOT max-size acyclic B:
#   In B1, |B| = 22 (missing u0, u1, u2 of C3), so FVS = 3? No, {u0} is a 1-vertex FVS of B1!
#   To make {u0, u1, u2} the MINIMUM FVS (fvs = 3), replace each u_i by a gadget that has fvs >= 1
#   independently of the rest! Wait: if u0, u1, u2 are in a C3 AND we add 3 disjoint digons?
#   Wait: in B1, fvs(D) = 1 (removing y or r or u0 breaks all cycles? Removing r breaks all back-arcs,
#   and removing u0 breaks C3, so fvs = 2!).
#   To make U = {u0, u1, u2} the UNIQUE minimum FVS (so B = V \ U is the UNIQUE max-size acyclic B!):
#   Give each u_i (i=0,1,2) a digon with a vertex in B? Wait: if u_i <-> x_i (x_i in B), then any FVS
#   must pick u_i or x_i! If u_i has TWO vertex-disjoint digons u_i <-> x_{i,1} and u_i <-> x_{i,2}
#   (where x_{i,1}, x_{i,2} are in B and dominated by r -> x_{i,1}, x_{i,2}, so they are in Y!),
#   THEN:
#   - Every FVS of size <= 3 MUST contain u_0, u_1, u_2 (otherwise it must pick BOTH x_{i,1} and x_{i,2},
#     costing >= 2 for that i, so total FVS >= 4!!).
#   - AND V \ {u_0, u_1, u_2} = B IS acyclic, so {u_0, u_1, u_2} IS THE UNIQUE MINIMUM FVS (fvs = 3),
#     and B IS THE UNIQUE MAXIMUM-SIZE ACYCLIC SUBSET OF D!!
#   Let's check the size n!
#   Core: r (1), y (1), x_{i,1}, x_{i,2} (6 vertices in Y!), u_0, u_1, u_2 (3 vertices in U) => 11 core vertices!
#   S2p: s sinks from y. T2: t sinks from each u_0, u_1, u_2 (3t sinks).
#   Total n = 11 + s + 3t.
#   K1 = 1 + 3t. Fails iff 2*(1 + 3t) > 11 + s + 3t <=> 3t > 9 + s <=> s <= 3t - 10.
#   Q(W) = 1 + s + t (since u_i -> r kills r, dropping all s of S2p, and C3 leaves t of T2!).
#   Fails iff 2*(1 + s + t) > 11 + s + 3t <=> s > t + 9 <=> s >= t + 10.
#   Need t + 10 <= 3t - 10 <=> 2t >= 20 <=> t >= 10!
#   Plug in t = 10, s = 20: n = 11 + 20 + 30 = 61!!
#   OH!! THAT IS LITERALLY LANE 29's EXACT n = 61 UNIQUE MAX-SIZE ACYCLIC B OBSTRUCTION!!
#   (And with 1 digon per u_i, 3 vertices x_i, core = 8: s <= 3t - 7 and s >= t + 7 => t = 7, s = 14 => n = 8 + 14 + 21 = 43!!
#   THAT IS LITERALLY LANE 29's EXACT n = 43 MAX-SIZE ACYCLIC B OBSTRUCTION!!)
print("\n=== Single-B Obstructions B2 (n=43, max-size acyclic B) and B3 (n=61, UNIQUE max-size acyclic B) ===")
def test_single_B_obstruction(k_digons_per_u, t, s, label):
    # 0: r, 1: y, 2..4: u0, u1, u2
    # 5 .. 5 + 3*k - 1: x_{i, m} (in Y, with r -> x_{i,m} and u_i <-> x_{i,m})
    # next s: S2p (y -> S2p)
    # next 3*t: T2 (u_i -> T2_i)
    cur = 5
    x_verts = [[] for _ in range(3)]
    for i in range(3):
        for _ in range(k_digons_per_u):
            x_verts[i].append(cur)
            cur += 1
    s2p_start = cur
    cur += s
    t2_start = cur
    cur += 3 * t
    n = cur
    adj = [set() for _ in range(n)]
    adj[0].add(1) # r -> y
    adj[1].update([2, 3, 4]) # y -> u0, u1, u2
    adj[2].add(3); adj[3].add(4); adj[4].add(2) # C3 on U
    for i, u in enumerate([2, 3, 4]):
        adj[u].add(0) # u -> r
        for x in x_verts[i]:
            adj[0].add(x) # r -> x (so x in Y)
            adj[u].add(x); adj[x].add(u) # digon u <-> x
    for v in range(s2p_start, s2p_start + s):
        adj[1].add(v)
    for i, u in enumerate([2, 3, 4]):
        for v in range(t2_start + i*t, t2_start + (i+1)*t):
            adj[u].add(v)

    B = set(range(n)) - {2, 3, 4}
    res = kls_peel_analysis(n, adj, B)
    # Verify FVS = 3 (and uniqueness when k=2) on the non-sink core (0 .. s2p_start-1)
    core_n = s2p_start
    min_fvs_sets = []
    for sz in range(1, 5):
        for comb in combinations(range(core_n), sz):
            rem = set(range(core_n)) - set(comb)
            if is_acyclic(n, adj, rem):
                min_fvs_sets.append(set(comb))
        if min_fvs_sets:
            break
    print(f"{label}: n={n} (floor={n//2}), fvs={len(min_fvs_sets[0])}, num_min_fvs={len(min_fvs_sets)}, min_fvs={min_fvs_sets[:3]}")
    print(f"  Analysis on B: {res}")
    # True QK check: {1} for n=25, or {1} + x? Wait: on n=43,61, {1} misses x_{i,m}? No: y -> u_i -> x_{i,m}, so {1} 2-dominates ALL of V!!
    ok_y, msg_y = verify_qk(n, adj, {1})
    print(f"  True QK {{y}} valid: {ok_y} ({msg_y}), size 1!")

test_single_B_obstruction(1, 7, 14, "Obstruction B2 (max-size acyclic B)")
test_single_B_obstruction(2, 10, 20, "Obstruction B3 (UNIQUE max-size acyclic B)")
