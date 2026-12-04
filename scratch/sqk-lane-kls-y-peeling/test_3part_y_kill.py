#!/usr/bin/env python3
"""Construct a 3-part chi_vec<=3 witness where ALL 3 maximized acyclic parts B_0, B_1, B_2
simultaneously defeat ALL 8 KLS + Y-peeling candidates (K1, QW, Y_H, Y_Z_safe, Y_Z_rep, YU_H, YU_Z_safe, YU_Z_rep)."""
import sys
sys.path.insert(0, "scratch/sqk-lane-kls-y-peeling")
from test_gadgets import make_digraph, eval_all_candidates, is_acyclic_and_kernel, is_maximal_acyclic, enum_qks, is_qk

def build_3part_kill_all_Y(m_sinks=30, digon_mode=True):
    """
    3-fold symmetric construction (i in {0,1,2}):
    For each i:
      Core_i (in V_i):
        r_i   : unique R0 vertex of part i
        y0_i  : hub of Y^(i), y0_i -> y1_i, y0_i -> UA_i
        y1_i  : sink-parent of Y^(i), y1_i -> UB_i, y1_i -> Sinks_i
      Notice we want V_0, V_1, V_2 to be ACYCLIC, and for each i:
        B_i = maximal acyclic extension of V_i.
      Where do UA_i = C3 = {a_{i,0}, a_{i,1}, a_{i,2}} and UB_i = C3 = {b_{i,0}, b_{i,1}, b_{i,2}} live in V_0 U V_1 U V_2?
      Put a_{i,0}, a_{i,1} in V_{i+1} and a_{i,2} in V_{i+2}!
      Put b_{i,0}, b_{i,1} in V_{i+1} and b_{i,2} in V_{i+2}!
      Put TB_i = {tb_{i,0}, tb_{i,1}, tb_{i,2}} in V_i (sources in B_i, with b_{i,j} -> tb_{i,j} -> y0_i)!

      WAIT: In part i, we need:
        - Every vertex of V \ B_i to form a cycle with B_i!
        - UA_i and UB_i are NOT in B_i (r_i -> y0_i -> UA_i -> r_i and r_i -> y1_i -> UB_i -> r_i!).
        - What about r_{i+1}, y0_{i+1}, y1_{i+1} in part i?
          They should be in U^(i) (NOT in B_i, NOT in Y^(i)) OR in Y^(i) (Wait: if y1_{i+1} is in Y^(i),
          then Sinks_{i+1} would be in S2'^(i) instead of T2^(i)! So y1_{i+1}, y1_{i+2} MUST NOT be in Y^(i)!).
        - Check: if we put ONLY {r_i, y0_i, y1_i} + {a_{i-1,0}, a_{i-1,1}, a_{i-2,2}} + {b_{i-1,0}, b_{i-1,1}, b_{i-2,2}}
          + TB_i + Sinks in B_i?
          WAIT: if a_{i-1,0} is in B_i, then a_{i-1,0} -> Sinks_{i-1} (Wait: Sinks_{i-1} is in B_i!),
          so if a_{i-1,0} is in Y^(i), then Sinks_{i-1} would be in S2'^(i)!
          HOW DO WE AVOID THAT?
          Make a_{i,0}, a_{i,1}, a_{i,2} point ONLY to Sinks_{i+1} and Sinks_{i+2}?!
          No! Look at the two possibilities for a_{i-1,0} in B_i:
          - If a_{i-1,0} is in R^(i) (NOT Y^(i)!), then a_{i-1,0} -> Sinks would violate R^(i) being independent!
          - So ANY vertex of B_i that has an arc to Sinks MUST be in Y^(i), which puts its sink-children in S2'^(i)!
          - Therefore, a sink s can be in T2^(i) ONLY IF ALL its in-neighbors lie OUTSIDE B_i (i.e. in U^(i))!
          - So for Sinks_k (k != i) to be in T2^(i), ALL in-neighbors of Sinks_k must lie in U^(i) = V \ (R^(i) U Y^(i))!
          - WAIT A SECOND! If Sinks_k is in S2'^(k) (so y1_k -> Sinks_k) AND in T2^(k+1) AND in T2^(k+2):
            Then in part k+1, y1_k must be in U^(k+1), AND in part k+2, y1_k must be in U^(k+2)!
            That's AUTOMATIC because y1_k is in V_k (NOT V_{k+1}, NOT V_{k+2})!
          - What about the vertices of U_A^(k+1) that point to Sinks_k?
            Wait: if u in U_A^(k+1) points to Sinks_k, then u is in V_{k+2} or V_k!
            - If u is in V_k, then in part k, Sinks_k is ALREADY in S2'^(k), so u in Y^(k) is FINE!!
            - If u is in V_{k+2}, then in part k+2, u would be in Y^(k+2), which would put Sinks_k in S2'^(k+2) instead of T2^(k+2)!
          - BINGO!! THAT'S THE EXACT 3-PART GEOMETRY!!
            Let each sink group G_k (k in {0,1,2}) be in:
              - S2'^(k)     (dominated by y1_k in Y^(k))
              - T2^(k+1)    (dominated by U_A^(k+1) \cap V_k -- wait: all 3 vertices of U_A^(k+1) can't be in V_k because U_A^(k+1) is a C3!)
              - So split U_A^(k+1) = {a_{k+1,0}, a_{k+1,1}} (in V_k) and {a_{k+1,2}} (in V_{k+2})!
              - Give Sinks_k (weight x_a + x_b) to a_{k+1,0} and a_{k+1,1} (which are in V_k, so they ONLY enter Y^(k), NOT Y^(k+2)!!),
                AND give a SECOND sink group H_k (weight x_c) to a_{k+1,2} (which is in V_{k+2}, so H_k is in S2'^(k+2), T2^(k+1), and T2^(k)!)
            Check weights in part i!
            Let each a_{i,0}, a_{i,1} (in V_{i-1}) get weight x_a, x_b of sinks (which are in S2'^(i-1), T2^(i), T2^(i+1)? Wait:
            a_{i,0} is in V_{i-1}, so in part i it is in U^(i), in part i+1 it is in U^(i+1), in part i-1 it is in Y^(i-1)!).
            HOLD EVERYTHING!! CHECK THAT!!
            If a_{i,0}, a_{i,1} are in V_{i-1} (NOT in B_i, NOT in B_{i+1}!):
              Then a sink s with in-neighbors {a_{i,0}, a_{i+1,0}}... wait:
              If s ONLY has in-neighbor a_{i,0} (in V_{i-1}) AND a_{i+1,2} (ALSO in V_{i-1}!!):
              Check where s lies in ALL THREE parts:
                - In part i-1: BOTH a_{i,0} and a_{i+1,2} are in V_{i-1} <= Y^(i-1), so s is in S2'^(i-1)!!
                - In part i:   a_{i,0} is in U^(i) and a_{i+1,2} is in U^(i), so s is in T2^(i)!!
                - In part i+1: a_{i,0} is in U^(i+1) and a_{i+1,2} is in U^(i+1), so s is in T2^(i+1)!!
    OH!! MY!! GOD!! THAT'S SO CLEAN!!
    Let's verify this 100% explicitly in code right now!
    """
    # Core vertices per i in {0,1,2}:
    # r[i], y0[i], y1[i] : in V_i (3*3 = 9)
    # A[i] = [a_{i,0}, a_{i,1}, a_{i,2}] : C3, with a_{i,0}, a_{i,1} in V_{i-1} and a_{i,2} in V_{i+1} (3*3 = 9)
    # Wait: if a_{i,0}, a_{i,1} are in V_{i-1} and a_{i,2} is in V_{i+1},
    # then in part i: A[i] is completely OUTSIDE V_i, and A[i] <= U^(i)!
    # In part i-1: a_{i,0}, a_{i,1} are in Y^(i-1) (we add r[i-1] -> a_{i,0}, a_{i,1} and y0[i-1] -> a_{i,0}, a_{i,1}),
    #   and a_{i,2} is in U^(i-1)!
    # Wait: in part i-1, does a_{i,2} form a cycle with B_{i-1}? YES, because a_{i,0} -> a_{i,1} -> a_{i,2} -> a_{i,0} is a C3 and a_{i,0}, a_{i,1} are in B_{i-1}!
    # B_cyc[i] = [b_{i,0}, b_{i,1}, b_{i,2}] : C3, with b_{i,0}, b_{i,1} in V_{i-1} and b_{i,2} in V_{i+1} (3*3 = 9)
    # TB[i] = [tb_{i,0}, tb_{i,1}, tb_{i,2}] : in V_i (3*3 = 9)
    #Wait: we also need r[i+1], y0[i+1], y1[i+1], TB[i+1] to form cycles with B_i so B_i = V_i U Sinks is MAXIMAL ACYCLIC!
    # Easy (digon_mode=True): add digons r[i] <-> r[i+1] (a K3 of digons on {r0, r1, r2})?
    # No, if r[i] -> r[i+1], then r[i+1] is in Y^(i)! We want r[i+1] in U^(i)!
    # To put v in U^(i) AND block v from B_i, just put a digon between v and y0[i] (or y1[i]): y0[i] <-> v?
    # Wait: if y0[i] -> v and v -> y0[i]:
    #   - v is NOT in N^+(r_i) = Y^(i), so v IS in U^(i)!!
    #   - v <-> y0[i] is a 2-cycle, so v CANNOT be added to B_i!!
    #   - Wait: if v -> y0[i], then in Q(W) for W <= U^(i), v could be in W and kill... no, v kills y0[i] (not r_i)!
    #   - Better: v -> r_i AND y1[i] -> v (a 3-cycle r_i -> y1[i] -> v -> r_i, 0 digons!!).
    #   - CHECK THAT 3-CYCLE: r_i -> y1[i] -> v -> r_i!
    #     - Is v in Y^(i)? NO! (No arc r_i -> v!)
    #     - Can v be added to B_i? NO! (r_i -> y1[i] -> v -> r_i is a 3-cycle in B_i U {v}!)
    #     - Does v -> r_i hurt Q(W)? NO, it HELPS kill r_i in Q(W)!
    #     - Does y1[i] -> v hurt Y_H or Y_Z? In Y_H, y0[i] -> y1[i] -> v puts v in H, wait: we want v in N^+(y0[i]) so v is NOT in H!
    #     - So use r_i -> y0[i] -> v -> r_i!! (ZERO DIGONS!!)!
    #     - WAIT A SECOND! Check if r_i -> y0[i] -> v -> r_i creates ANY cycle inside V_i, V_{i+1}, V_{i+2}!
    #       v is in V_{i+1} or V_{i+2}, while r_i, y0[i] are in V_i, so NONE of these arcs are inside any single V_j!!
    #       THEREFORE V_0, V_1, V_2 REMAIN 100% ACYCLIC, AND THE GRAPH IS 100% ORIENTED (0 DIGONS)!!
    #       (Just check that for v = y0[i+1], we don't have both y0[i]->y0[i+1] and y0[i+1]->y0[i]:
    #        use y0[i] -> v for v in {y0[i+1], r[i+1], y1[i+1]} and y1[i] -> v for v in {y0[i+2], r[i+2], y1[i+2]}!)
    idx = 0
    r = [idx + i for i in range(3)]; idx += 3
    y0 = [idx + i for i in range(3)]; idx += 3
    y1 = [idx + i for i in range(3)]; idx += 3
    A = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    Bc = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    TB = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9

    # Sinks: for each k in {0,1,2}, we have 3 groups of sinks in S2'^(k) & T2^(k+1) & T2^(k+2)?
    # Wait: a_{k+1,0}, a_{k+1,1} are in V_k (hence Y^(k)), and a_{k+2,2} is in V_k (hence Y^(k))!
    # So for each k in {0,1,2}, create 2 sink groups:
    #   G0[k] (size m_sinks): in-neighbors a_{k+1,0} (in V_k) and a_{k+2,2} (in V_k) -> in S2'^(k), T2^(k+1) [under a_{k+1,0}], T2^(k+2) [under a_{k+2,2}]!
    #   G1[k] (size m_sinks): in-neighbors a_{k+1,1} (in V_k) and a_{k+2,2} (in V_k) -> in S2'^(k), T2^(k+1) [under a_{k+1,1}], T2^(k+2) [under a_{k+2,2}]!
    # WAIT A SECOND! Check that!!
    # In part k+2, BOTH G0[k] and G1[k] are under a_{k+2,2} (size 2*m_sinks)!
    # Meanwhile, in part k+2, G0[k+1] is under a_{k+2,0} (size m_sinks) and G1[k+1] is under a_{k+2,1} (size m_sinks)!
    # So in part i, the 3 vertices of A[i] = {a_{i,0}, a_{i,1}, a_{i,2}} have sink weights:
    #   a_{i,0}: m_sinks (from G0[i-1])
    #   a_{i,1}: m_sinks (from G1[i-1])
    #   a_{i,2}: 2*m_sinks (from G0[i-2] U G1[i-2])!
    # Wait: then W = {a_{i,2}} in C3 misses ONLY a_{i,1} (weight m_sinks)!
    # We want EVERY vertex of A[i] to miss a BIG weight!
    # With weights (x_0, x_1, x_2) on C3, min missed weight is min(x_0, x_1, x_2)!
    # Here x_0 = x_1 = m, x_2 = 2m, so min missed is m!
    # Total sinks = 3 * 2m = 6m!
    # In part i:
    #   |S2'^(i)| = 2m (G0[i] U G1[i])
    #   |T2^(i)|  = 4m (G0[i-1], G1[i-1], G0[i-2], G1[i-2])
    #   |K1^(i)|  ~ 4m > 3m!
    #   |Q^(i)(W)| ~ 2m (S2') + m (min missed T2) = 3m! (TIE! 3m == 3m!)
    # Aha!! To beat 3m strictly, make G0[k] have weight w0 and G1[k] have weight w1? No, x_0+x_1 = x_2 forces min(x_0,x_1,x_2) <= x_2/2 = T2/4, so S2' + T2/4 = 2m + m = 3m = n/2!
    # THAT'S WHY LANE 31 USED TWO DISJOINT C3's IN A[i] (or a C5 in A[i])!!
    # CHECK C5 IN A[i] = {a_{i,0}, a_{i,1}, a_{i,2}, a_{i,3}, a_{i,4}}!
    # Split C5 into 3 vertices in V_{i-1} ({0, 1, 3} -> acyclic!) and 2 vertices in V_{i+1} ({2, 4} -> acyclic!)!
    # Wait: in C5, a QK has size 2 (e.g. {0, 2}), which misses ONLY 1 vertex ({4})! That's 1/5, worse than 1/3.
    # What about TWO disjoint C3's in A[i] (A1[i] and A2[i], just like Lane 31!)?
    #   A1[i] has 2 verts in V_{i-1} and 1 vert in V_{i+1};
    #   A2[i] has 1 vert in V_{i-1} and 2 verts in V_{i+1}!
    #   Now EVERY sink has weight x_a, x_b, x_c with:
    #     In A1[i]: weights (x_a, x_b, x_c) -> min missed = min(x_a, x_b, x_c)
    #     In A2[i]: weights (x_c, x_a, x_b) -> min missed = min(x_a, x_b, x_c)!
    #   Total T2 = 2*(x_a + x_b + x_c), S2' = x_a + x_b + x_c!
    #   Wait: if x_a = x_b = x_c = m:
    #     Total sinks = 3 * 3m = 9m! (half = 4.5m)
    #     |S2'| = 3m, |T2| = 6m!
    #     |K1| ~ 6m > 4.5m!!
    #     |Q(W)| ~ |S2'| + min_missed(A1) + min_missed(A2) = 3m + m + m = 5m > 4.5m!!
    #   WHOA!! 5m > 4.5m (5/9 > 1/2) WITH EQUAL WEIGHTS!!
    #   Wait: check that A1[i] has 2 verts in V_{i-1} (receiving sinks of S2'^(i-1), weight 2m) and 1 vert in V_{i+1} (receiving sinks of S2'^(i+1), weight m)!
    #   And A2[i] has 1 vert in V_{i-1} (weight m) and 2 verts in V_{i+1} (weight 2m)!
    #   Total in S2'^(i-1) from A1[i] and A2[i] = 2m + m = 3m, and total in S2'^(i+1) = m + 2m = 3m!
    #   IT MATCHES 100% PERFECTLY!!
    idx = 0
    r = [idx + i for i in range(3)]; idx += 3
    y0 = [idx + i for i in range(3)]; idx += 3
    y1 = [idx + i for i in range(3)]; idx += 3
    A1 = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    A2 = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    Bc = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    TB = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9

    # 3 sink groups per k in {0,1,2}: S[k][0], S[k][1], S[k][2], each of size m_sinks
    S = [[[idx + (3*k + j)*m_sinks + t for t in range(m_sinks)] for j in range(3)] for k in range(3)]
    idx += 9 * m_sinks
    n = idx

    # Partition V = V_0 U V_1 U V_2 (plus Sinks in all 3 B_i):
    Vpart = [set() for _ in range(3)]
    for i in range(3):
        Vpart[i].update([r[i], y0[i], y1[i]] + TB[i])
        # A1[i]: 0,1 in V_{i-1}; 2 in V_{i+1}
        Vpart[(i - 1) % 3].update([A1[i][0], A1[i][1]])
        Vpart[(i + 1) % 3].add(A1[i][2])
        # A2[i]: 0 in V_{i-1}; 1,2 in V_{i+1}
        Vpart[(i - 1) % 3].add(A2[i][0])
        Vpart[(i + 1) % 3].update([A2[i][1], A2[i][2]])
        # Bc[i]: 0,1 in V_{i-1}; 2 in V_{i+1}
        Vpart[(i - 1) % 3].update([Bc[i][0], Bc[i][1]])
        Vpart[(i + 1) % 3].add(Bc[i][2])

    arcs = []
    for i in range(3):
        # r[i] -> y0[i], y1[i], and ALL other vertices of V_i \ (r[i], TB[i]) so they are in Y^(i)!
        other_Vi = Vpart[i] - {r[i], y0[i], y1[i]} - set(TB[i])
        arcs += [(r[i], y0[i]), (r[i], y1[i]), (y0[i], y1[i])]
        for v in other_Vi:
            arcs += [(r[i], v), (y0[i], v)]
        # C3s: A1[i], A2[i], Bc[i]
        for C in (A1[i], A2[i], Bc[i]):
            arcs += [(C[0], C[1]), (C[1], C[2]), (C[2], C[0])]
        # y0[i] -> A1[i], A2[i]; A1[i], A2[i] -> r[i]
        for u in A1[i] + A2[i]:
            arcs += [(y0[i], u), (u, r[i])]
        # y1[i] -> Bc[i]; Bc[i] -> r[i]
        for u in Bc[i]:
            arcs += [(y1[i], u), (u, r[i])]
        # TB[i]: Bc[i][j] -> TB[i][j] -> y0[i]
        for j in range(3):
            arcs += [(Bc[i][j], TB[i][j]), (TB[i][j], y0[i])]
        # Block all remaining vertices of V \ B_i (specifically r[j], y0[j], y1[j], TB[j] for j != i)
        # so they are in U^(i) and cannot enter B_i:
        # Use r[i] -> y0[i] -> v -> r[i] for v in V_{i+1} (wait: check no digon with y0[i+1] -> y0[i]!)
        # Better: y0[i] -> {r[i+1], y0[i+1], y1[i+1]} U TB[i+1] and those -> r[i];
        #         y1[i] -> {r[i+2], y0[i+2], y1[i+2]} U TB[i+2] and those -> r[i]?
        # Check digons between i and i+1:
        #   i -> i+1: y0[i] -> {r[i+1], y0[i+1], y1[i+1], TB[i+1]}, and {r[i+1], y0[i+1], y1[i+1], TB[i+1]} -> r[i]
        #   (i+1) -> i (i.e. i -> i+2): y1[i+1] -> {r[i], y0[i], y1[i], TB[i]}!
        #   Wait: y0[i] -> y1[i+1] AND y1[i+1] -> y0[i] would be a digon (only 3 digons total if digon_mode=True)!
        #   Let's check digon_mode=True first (it's 3-colorable/chi_vec<=3)!
        bc_set = set(Bc[i])
        a_set = set(A1[i]) | set(A2[i])
        for j in ((i + 1) % 3, (i + 2) % 3):
            for v in Vpart[j]:
                if v not in bc_set and v not in a_set:
                    arcs += [(y1[i], v), (v, r[i])]

        # Sinks S[i][0], S[i][1], S[i][2] (all in S2'^(i) via y1[i] -> S[i][*],
        # AND in T2^(i+1) via A1[i+1][0], A1[i+1][1], A2[i+1][0] (all in V_i!),
        # AND in T2^(i+2) via A1[i+2][2], A2[i+2][1], A2[i+2][2] (all in V_i!)):
        p1 = [A1[(i + 1) % 3][0], A1[(i + 1) % 3][1], A2[(i + 1) % 3][0]]
        p2 = [A1[(i + 2) % 3][2], A2[(i + 2) % 3][1], A2[(i + 2) % 3][2]]
        for j in range(3):
            for s in S[i][j]:
                arcs += [(y1[i], s), (p1[j], s), (p2[j], s)]

    n, out, inn = make_digraph(n, arcs)
    all_sinks = {s for k in range(3) for j in range(3) for s in S[k][j]}
    Bs = [Vpart[i] | all_sinks for i in range(3)]
    return n, out, inn, Bs, Vpart

n, out, inn, Bs, Vpart = build_3part_kill_all_Y(m_sinks=18)
print(f"3-Part Witness n={n} (half={n//2}):")
# Verify Vpart is a valid 3-acyclic partition (chi_vec <= 3)
for i in range(3):
    ok, _ = is_acyclic_and_kernel(Vpart[i], out, inn)
    assert ok, f"Vpart[{i}] not acyclic!"
    assert is_maximal_acyclic(Bs[i], n, out, inn), f"Bs[{i}] not maximal acyclic!"
print("  [PASS] chi_vec(D) <= 3 and all 3 B_i are maximal acyclic!")
# Fast exact check using bitmasks over the 45-vertex core (the 162 sinks are pure sinks!)
core_n = 45
def eval_part_fast(i):
    V = set(range(n))
    _, R = is_acyclic_and_kernel(Bs[i], out, inn)
    Y = set()
    for u in R: Y |= out[u]
    U = V - R - Y
    R0 = set(R)
    for v in sorted(R):
        Y2 = set()
        for u in (R0 - {v}): Y2 |= out[u]
        if Y2 == Y: R0.remove(v)
    Rrem = R - R0
    S2p = {x for x in Rrem if inn[x] & Y}
    T2 = Rrem - S2p
    K1 = R0 | T2
    print(f"  Part {i}: |R|={len(R)} |R0|={len(R0)} (R0={sorted(R0)}) |S2'|={len(S2p)} |T2|={len(T2)} |Y|={len(Y)} |U|={len(U)} |K1|={len(K1)}")
    qY = enum_qks(Y, out, inn)
    print(f"    |Q(D[Y])|={len(qY)}, Q(D[Y])={[sorted(q) for q in qY]}")
    for QY0 in qY:
        np = set(QY0)
        for u in QY0: np |= out[u]
        npp = set(np)
        for u in np: npp |= out[u]
        H = V - np
        Z = V - npp
        iso_H = {v for v in H if not (inn[v] & H) and not (out[v] & H)}
        qZ = enum_qks(Z, out, inn)
        valid_safe = [QZ for QZ in qZ if not (set().union(*(out[u] for u in QZ)) & QY0)]
        valid_rep = []
        for QZ in qZ:
            out_QZ = set().union(*(out[u] for u in QZ)) if QZ else set()
            cand = QZ | (QY0 - out_QZ)
            if is_qk(cand, V, out):
                valid_rep.append(cand)
        print(f"    QY0={sorted(QY0)}: |H|={len(H)} |iso_H|={len(iso_H)} |Z|={len(Z)} Z={sorted(Z)} valid_safe={len(valid_safe)} valid_rep={len(valid_rep)}")

for i in range(3):
    eval_part_fast(i)
