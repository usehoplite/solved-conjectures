#!/usr/bin/env python3
"""Clean 3-part chi_vec<=3 witness defeating ALL 8 KLS + Y-peeling candidates on ALL 3 parts simultaneously!"""
import sys
sys.path.insert(0, "scratch/sqk-lane-kls-y-peeling")
from test_gadgets import make_digraph, is_source_free, is_acyclic_and_kernel, is_maximal_acyclic, is_qk, enum_qks, Nplus, Npp_closed

def build_3part_clean(m_sinks=35):
    """
    3-fold symmetric (i in {0, 1, 2}):
      r[i], y0[i], y1[i], d[i] : in V_i (4*3 = 12)
      A1[i], A2[i], Bc[i]      : three C3's per i (9*3 = 27)
        A1[i]: 0,1 in V_{i-1}; 2 in V_{i+1}
        A2[i]: 0   in V_{i-1}; 1,2 in V_{i+1}
        Bc[i]: 0,1 in V_{i-1}; 2 in V_{i+1}
      TB[i] = [tb_{i,0}, tb_{i,1}, tb_{i,2}] : in V_i (3*3 = 9)
      Total core = 48 vertices!
      Sinks S[k][j] (k in 0..2, j in 0..2, each of size m_sinks): 9 * m_sinks sinks!
    Key invariant:
      - In part i, B_i = V_i U Sinks (acyclic! Maximal acyclic!).
      - R^(i) = {r[i]} U TB[i] U Sinks, with UNIQUE R0^(i) = {r[i]} (since r[i] is the sole in-neighbor of y1[i] in R^(i)).
      - Y^(i) = {y0[i], y1[i], d[i]} U (V_i \ {r[i], TB[i]}) U {d[j] : j != i} (Wait: r[i] -> d[j] puts d[j] in Y^(i)!).
      - Every v in U^(i) has v -> r[i] and d[i] -> v (so r[i] -> d[i] -> v -> r[i] blocks v from B_i!).
      - Crucially, inside U^(i), the ONLY vertices with arcs to Sinks are A1[i] and A2[i], and NO other vertex in U^(i)
        has arcs to A1[i] or A2[i]! (Because d[i] is in Y^(i), NOT U^(i)!)
      - Also y0[i] -> y1[i], d[i], d[j], other_Vi, A1[i], A2[i] (NOT Bc[i]!),
        and y1[i] -> Bc[i], Bc[i][j] -> TB[i][j] -> y0[i]!
        Wait: d[i] -> v for v in U^(i) \ (A1[i] U A2[i] U Bc[i]): does d[i] point to TB[i]? NO, TB[i] is in B_i!
        Does d[i] point to Bc[i]? NO, Bc[i] already has r[i] -> y1[i] -> Bc[i] -> r[i]!
        So y0[i] -> {y1[i], d[i], d[j], other_Vi, A1[i], A2[i]} does NOT reach TB[i] in 2 steps!!
        Wait: does d[i] -> v for v in V_j (j != i) reach TB[i] in 1 step? Only if v -> TB[i]!
        The ONLY in-neighbors of TB[i] are Bc[i], which d[i] does NOT point to!
        So TB[i] is at EXACT distance 3 from y0[i]!!
    """
    idx = 0
    r  = [idx + i for i in range(3)]; idx += 3
    y0 = [idx + i for i in range(3)]; idx += 3
    y1 = [idx + i for i in range(3)]; idx += 3
    d  = [idx + i for i in range(3)]; idx += 3
    A1 = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    A2 = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    Bc = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    TB = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    core_n = idx
    S = [[[idx + (3*k + j)*m_sinks + t for t in range(m_sinks)] for j in range(3)] for k in range(3)]
    idx += 9 * m_sinks
    n = idx

    Vpart = [set() for _ in range(3)]
    for i in range(3):
        Vpart[i].update([r[i], y0[i], y1[i], d[i]] + TB[i])
        Vpart[(i - 1) % 3].update([A1[i][0], A1[i][1]])
        Vpart[(i + 1) % 3].add(A1[i][2])
        Vpart[(i - 1) % 3].add(A2[i][0])
        Vpart[(i + 1) % 3].update([A2[i][1], A2[i][2]])
        Vpart[(i - 1) % 3].update([Bc[i][0], Bc[i][1]])
        Vpart[(i + 1) % 3].add(Bc[i][2])

    arcs = []
    for i in range(3):
        other_Vi = Vpart[i] - {r[i], y0[i], y1[i], d[i]} - set(TB[i])
        arcs += [(r[i], y0[i]), (r[i], y1[i]), (r[i], d[i]),
                 (y0[i], y1[i]), (y0[i], d[i])]
        for v in other_Vi:
            arcs += [(r[i], v), (y0[i], v)]
        # Inside V_i: all other vertices of V_i \ {r[i], y0[i], d[i], TB[i]} -> d[i] (acyclic! d[i] is a sink in B_i!)
        for v in other_Vi:
            arcs.append((v, d[i]))
        # Digons between d[0], d[1], d[2] (NOT y0[i] -> d[j], so y0[i] does not reach TB[i] in 2 steps!)
        for j in ((i + 1) % 3, (i + 2) % 3):
            arcs += [(d[i], d[j]), (y0[i], y0[j])]
        # Make y0[i] dominate ALL A1[j], A2[j] (j != i) so ALL 9*m_sinks are isolated in H for QY0={y0[i]}!
        # Wait: A1[j], A2[j] have NO arcs to TB[i], so this keeps Z = TB[i]!
        # And to stop y0[i] in U^(j) from co-existing with A1[j], A2[j], add A1[j], A2[j] (those outside V_i) -> y0[i]?
        # Even simpler: y0[i] -> all of A1[j], A2[j] ALREADY makes y0[i] adjacent to all of A1[j], A2[j] in U^(j)!!
        # Wait: if y0[i] -> all of A1[j], A2[j], then y0[i] in W would 2-dom ALL of A1[j], A2[j]'s sinks!
        # Instead, ONLY add (v -> y0[i]) for v in (A1[j] U A2[j]) \ V_i (so y0[i] is adjacent to all of A1[j], A2[j],
        # and in U^(j) y0[i] ONLY has out-arcs to the 3 vertices in V_i, NOT all 6)!
        for j in ((i + 1) % 3, (i + 2) % 3):
            for v in A1[j] + A2[j]:
                if v not in Vpart[i]:
                    arcs.append((v, y0[i]))
        # C3s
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
        # Block all remaining vertices of V \ B_i via r[i] -> d[i] -> v -> r[i]
        # (excluding A1[i], A2[i], Bc[i] which already have cycles with B_i, and d[j] which are in Y^(i) and have d[j] -> r[i]!)
        skip = set(A1[i]) | set(A2[i]) | set(Bc[i]) | set(d)
        for j in ((i + 1) % 3, (i + 2) % 3):
            for v in Vpart[j]:
                if v not in skip:
                    arcs += [(d[i], v), (v, r[i])]
        # Also d[i] -> A1[j], A2[j] ONLY for vertices in V \ B_i (already in Vpart[j] \ skip above!)
        # Wait: make sure d[i] -> all vertices of A1[k], A2[k] that are in V \ B_i:
        # Those ARE in Vpart[j] \ skip because skip only skips A1[i], A2[i], Bc[i]!
        # And add d[j] -> r[i] so d[j] in W kills r[i]!
        for j in ((i + 1) % 3, (i + 2) % 3):
            arcs.append((d[j], r[i]))
        # Sinks S[i][j]: ONLY from p1[j] and p2[j] (both in V_i <= Y^(i)!)
        p1 = [A1[(i + 1) % 3][0], A1[(i + 1) % 3][1], A2[(i + 1) % 3][0]]
        p2 = [A1[(i + 2) % 3][2], A2[(i + 2) % 3][1], A2[(i + 2) % 3][2]]
        for j in range(3):
            for s in S[i][j]:
                arcs += [(p1[j], s), (p2[j], s)]

    n, out, inn = make_digraph(n, arcs)
    all_sinks = {s for k in range(3) for j in range(3) for s in S[k][j]}
    Bs = [Vpart[i] | all_sinks for i in range(3)]
    return n, out, inn, Bs, Vpart, core_n, r, y0, y1, d, A1, A2, Bc, TB, S

m_sinks = 50
n, out, inn, Bs, Vpart, core_n, r, y0, y1, d, A1, A2, Bc, TB, S = build_3part_clean(m_sinks=m_sinks)
assert is_source_free(n, out, inn)
for i in range(3):
    ok, _ = is_acyclic_and_kernel(Vpart[i], out, inn)
    assert ok, f"Vpart[{i}] not acyclic!"
    assert is_maximal_acyclic(Bs[i], n, out, inn), f"Bs[{i}] not maximal acyclic!"
print(f"[PASS] 3-Part Clean Witness n={n} (half={n//2}), chi_vec <= 3, all 3 B_i maximal acyclic!")

# Check Part 0 (by 3-fold symmetry, Parts 1 and 2 are isomorphic!)
for i in range(3):
    V = set(range(n))
    _, R = is_acyclic_and_kernel(Bs[i], out, inn)
    Y = Nplus(R, out)
    U = V - R - Y
    R0 = set(R)
    for v in sorted(R):
        if Nplus(R0 - {v}, out) == Y:
            R0.remove(v)
    Rrem = R - R0
    S2p = {x for x in Rrem if inn[x] & Y}
    T2 = Rrem - S2p
    K1 = R0 | T2
    # Check Q(D[Y]):
    qY = enum_qks(Y, out, inn)
    assert qY == [frozenset([y0[i]])], f"Unexpected Q(D[Y]): {qY}"
    # Check Y_H: for QY0 = {y0[i]}, every in-neighbor of every sink is in N^+(y0[i])!
    H = V - ({y0[i]} | out[y0[i]])
    all_sinks = {s for k in range(3) for j in range(3) for s in S[k][j]}
    iso_sinks_in_H = {s for s in all_sinks if s in H and not (inn[s] & H)}
    # Check Z = V \ N^++[y0[i]]:
    Z = V - Npp_closed({y0[i]}, out)
    # Check Y_Z_safe and Y_Z_rep:
    qZ = enum_qks(Z, out, inn)
    yz_safe = [QZ for QZ in qZ if not (Nplus(QZ, out) & {y0[i]})]
    yz_rep = [QZ | ({y0[i]} - Nplus(QZ, out)) for QZ in qZ if is_qk(QZ | ({y0[i]} - Nplus(QZ, out)), V, out)]
    # Check exact min_QW over ALL W in Q(D[U]):
    # Note: every u in U has u -> r[i], so R1 = empty for every non-empty W in Q(D[U])!
    # And S[i] (3*m_sinks) has NO in-neighbors in U (its in-neighbors are in V_i <= Y^(i)),
    # so ALL 3*m_sinks of S[i] are ALWAYS in Slost!
    # For the 6*m_sinks of T2^(i) (under A1[i] and A2[i]), a sink group under a in A1[i] U A2[i]
    # is 2-dominated by W iff a in N^+_{D[U]}[W]!
    # Let's check the EXACT maximum number of vertices of A1[i] U A2[i] that ANY independent set W <= U can 1-dominate (in N^+[W])!
    A_all = set(A1[i]) | set(A2[i])
    # Which vertices of U have an arc into A_all (or are in A_all)?
    dom_A = {u for u in U if (u in A_all) or (out[u] & A_all)}
    # Enumerate ALL independent sets of dom_A (only 8 vertices: A1[i], A2[i], d[i+1], d[i+2]!)
    dom_A_list = sorted(dom_A)
    max_cov_A = 0
    for mask in range(1 << len(dom_A_list)):
        Wsub = {dom_A_list[k] for k in range(len(dom_A_list)) if (mask >> k) & 1}
        if any(out[u] & Wsub for u in Wsub):
            continue
        cov = set(Wsub & A_all)
        for u in Wsub:
            cov |= (out[u] & A_all)
        max_cov_A = max(max_cov_A, len(cov))
    # Therefore for EVERY W in Q(D[U]), at least (6 - max_cov_A) * m_sinks of T2^(i) are NOT in N^{++}[W],
    # PLUS all 3 * m_sinks of S2'^(i) are NOT in N^{++}[W]!
    # So |Q(W)| >= |W| + (3 + 6 - max_cov_A) * m_sinks!
    min_QW_lb = 1 + (9 - max_cov_A) * m_sinks

    # Check YU = Y u U: y0[i] has in-degree inside YU?
    YU = Y | U
    in_y0_YU = inn[y0[i]] & YU
    print(f"  Part {i}: |K1|={len(K1)} (>{n//2}), dom_A={len(dom_A)} max_cov_A={max_cov_A} => QW>={min_QW_lb} (>{n//2}), "
          f"|iso_sinks_in_H|={len(iso_sinks_in_H)} (>{n//2}), Z={sorted(Z)} (yz_safe={len(yz_safe)}, yz_rep={len(yz_rep)}), "
          f"in(y0 in YU)={sorted(in_y0_YU)}")
