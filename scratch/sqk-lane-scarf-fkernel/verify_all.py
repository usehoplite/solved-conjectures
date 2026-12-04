#!/usr/bin/env python3
"""
Exact Fraction verification suite for Lane: Scarf's Lemma, Fractional Kernels,
& Bipartisan-Pivot / Local-King Constructions.
"""
from fractions import Fraction
import random
import sys

sys.path.insert(0, "scratch/sqk-lane-scarf-fkernel")
from test_target1_scarf import (
    exact_lp_min,
    scarf_solve,
    make_digraph,
    cycle_digraph,
    paley7,
    w5,
    all_transitive_cliques,
    all_quasi_kernels,
)

def solve_skew_exact(M):
    """Solve skew-symmetric zero-sum game M exactly in Fraction arithmetic:
       returns pi >= 0, sum(pi) = 1 such that pi^T M >= 0 (i.e. sum_a pi[a] M[a][b] >= 0)."""
    n = len(M)
    if n == 0:
        return []
    if n == 1:
        return [Fraction(1)]
    A_ub = [[Fraction(M[i][j]) + 2 for j in range(n)] for i in range(n)]
    b_ub = [Fraction(1)] * n
    opt, y = exact_lp_min([-1] * n, A_ub, b_ub)
    s = sum(y)
    assert s > 0
    pi = [v / s for v in y]
    assert sum(pi) == 1
    for b in range(n):
        val = sum(pi[a] * M[a][b] for a in range(n))
        assert val >= 0, f"Skew game failed at b={b}: {val}"
    return pi

def is_quasi_kernel(adj, Q):
    n = len(adj)
    Qset = set(Q)
    for u in Qset:
        for v in Qset:
            if u != v and v in adj[u]:
                return False
    cov = set(Qset)
    for u in Qset:
        cov |= adj[u]
        for w in adj[u]:
            cov |= adj[w]
    return len(cov) == n

def is_quasi_transitive(adj):
    n = len(adj)
    for x in range(n):
        for y in adj[x]:
            for z in adj[y]:
                if z != x and (z not in adj[x] and x not in adj[z]):
                    return False
    return True

def verify_target1_s1():
    print("[1/4] Verifying Target 1 (S1): Aharoni-Holzman Fractional Kernels...")
    # 1a. W5 (n=5): Scarf sum(x) = 3 > 5/2
    adj_w5 = w5()
    clq = all_transitive_cliques(adj_w5)
    A = [[1 if v in K else 0 for v in range(5)] for K in clq]
    x_w5, _, _ = scarf_solve(A, [1] * len(clq), [list(K) for K in clq])
    assert sum(x_w5) == Fraction(3) > Fraction(5, 2)
    print(f"  PASS W5 (n=5): Scarf AH kernel sum(x) = {sum(x_w5)} > 5/2")

    # 1b. Paley7 + 8 sinks (n=15, oriented, source-free): Scarf sum(x) = 23/3 > 15/2
    p7 = paley7()
    arcs_p7_8 = [(u, v) for u in range(7) for v in p7[u]] + [(0, 7 + i) for i in range(8)]
    adj_p7_8 = make_digraph(15, arcs_p7_8)
    clq = all_transitive_cliques(adj_p7_8)
    A = [[1 if v in K else 0 for v in range(15)] for K in clq]
    x_p7_8, _, _ = scarf_solve(A, [1] * len(clq), [list(K) for K in clq])
    assert sum(x_p7_8) == Fraction(23, 3) > Fraction(15, 2)
    print(f"  PASS Paley7+8sinks (n=15, oriented sf): Scarf AH kernel sum(x) = {sum(x_p7_8)} > 15/2")

    # 1c. Strongly connected oriented D_2 = Paley7 + 2 back-arc vertices per vertex (n=21):
    #     EVERY AH fractional kernel satisfies sum(x) >= 35/3 > 21/2!
    n = 21
    arcs_d2 = [(u, v) for u in range(7) for v in p7[u]]
    for v in range(7):
        for j in range(2):
            w = 7 + 2 * v + j
            arcs_d2.append((v, w))
            arcs_d2.append((w, (v - 1) % 7))
    adj_d2 = make_digraph(n, arcs_d2)
    # Check oriented and strongly connected
    for u in range(n):
        for v in adj_d2[u]:
            assert u not in adj_d2[v], "Not oriented!"
    for s in range(n):
        vis = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in adj_d2[u]:
                if v not in vis:
                    vis.add(v)
                    stack.append(v)
        assert len(vis) == n, "Not strongly connected!"
    # Exact LP min sum(x) over ALL AH fractional kernels of D_2
    clq_d2 = all_transitive_cliques(adj_d2)
    in_nb = [{u for u in range(n) if v in adj_d2[u]} | {v} for v in range(n)]
    A_clq = [[1 if v in K else 0 for v in range(n)] for K in clq_d2]
    A_dom = [[-1 if u in in_nb[v] else 0 for u in range(n)] for v in range(n)]
    min_sum, x_min = exact_lp_min([1] * n, A_clq + A_dom, [1] * len(clq_d2) + [-1] * n)
    assert min_sum == Fraction(35, 3) > Fraction(21, 2)
    print(f"  PASS D_2 (n=21, strongly connected oriented): LP min sum(x) = {min_sum} > 21/2 (matches (14*2+7)/3)")

def verify_target1_s2():
    print("[2/4] Verifying Target 1 (S2): Direct Scarf on Q(D)...")
    # 2a. S2a-WLQK refuted on C5 (n=5)
    adj_c5 = cycle_digraph(5)
    qks = all_quasi_kernels(adj_c5)
    nQ = len(qks)
    np_v = [adj_c5[v] | {v} for v in range(5)]
    n_plus_Q = [set().union(*(np_v[u] for u in Q)) for Q in qks]
    A_wlqk = [[1 if v in n_plus_Q[q] else 0 for q in range(nQ)] for v in range(5)]
    for pname, keyfn in [
        ("inQ_first", lambda v, q: (0 if v in qks[q] else 1, -len(n_plus_Q[q]), q)),
        ("outN_first", lambda v, q: (1 if v in qks[q] else 0, -len(n_plus_Q[q]), q)),
    ]:
        prefs = [sorted([q for q in range(nQ) if A_wlqk[v][q] > 0], key=lambda q, v=v: keyfn(v, q)) for v in range(5)]
        x, _, _ = scarf_solve(A_wlqk, [1] * 5, prefs)
        min_p = min(sum(x[q] for q in range(nQ) if A_wlqk[v][q] > 0) for v in range(5)) / sum(x)
        assert min_p == Fraction(0) < Fraction(1, 2)
    print("  PASS S2a-WLQK refuted on C5 (n=5): minP = 0 < 1/2 for both inQ_first and outN_first")

    # 2b. S2b-FSQK large|Q| & large|N+| refuted at n=6
    arcs_n6 = [(0,1),(0,2),(0,4),(1,2),(1,5),(2,0),(2,4),(3,1),(3,4),(4,1),(4,3),(5,1),(5,2),(5,4)]
    adj_n6 = make_digraph(6, arcs_n6)
    qks6 = all_quasi_kernels(adj_n6)
    nQ6 = len(qks6)
    np6 = [adj_n6[v] | {v} for v in range(6)]
    npQ6 = [set().union(*(np6[u] for u in Q)) for Q in qks6]
    act6 = [v for v in range(6) if any(v in Q for Q in qks6)]
    A6 = [[1 if v in Q else 0 for Q in qks6] for v in act6]
    for pname, keyfn in [("large|Q|", lambda q: (-len(qks6[q]), q)), ("large|N+|", lambda q: (-len(npQ6[q]), q))]:
        prefs = [sorted([q for q in range(nQ6) if A6[r][q] > 0], key=keyfn) for r in range(len(act6))]
        x, _, _ = scarf_solve(A6, [1] * len(act6), prefs)
        max_p = max(sum(x[q] for q in range(nQ6) if A6[r][q] > 0) for r in range(len(act6))) / sum(x)
        assert sum(x) == Fraction(1) and max_p == Fraction(1) > Fraction(1, 2)
    print("  PASS S2b-FSQK large|Q| and large|N+| refuted at n=6: sum(x) = 1, maxP = 1 > 1/2")

    # 2c. S2b-FSQK ALL global orders refuted on GKTY-14 (n=14, oriented, source-free)
    p7 = paley7()
    arcs_14 = [(u, v) for u in range(7) for v in p7[u]] + [(z, 7 + z) for z in range(7)]
    adj_14 = make_digraph(14, arcs_14)
    qks14 = all_quasi_kernels(adj_14)
    assert len(qks14) == 56
    assert all(set(Q1) & set(Q2) for Q1 in qks14 for Q2 in qks14)
    min_qks14 = [Q for Q in qks14 if not any(set(Q2) < set(Q) for Q2 in qks14)]
    assert len(min_qks14) == 7
    np14 = [adj_14[v] | {v} for v in range(14)]
    for label, Qlist in [("Minimal7", min_qks14), ("All56", qks14)]:
        nQ = len(Qlist)
        npQ = [set().union(*(np14[u] for u in Q)) for Q in Qlist]
        A14 = [[1 if v in Q else 0 for Q in Qlist] for v in range(14)]
        for pname, keyfn in [
            ("small|Q|", lambda q: (len(Qlist[q]), q)),
            ("large|Q|", lambda q: (-len(Qlist[q]), q)),
            ("small|N+|", lambda q: (len(npQ[q]), q)),
            ("large|N+|", lambda q: (-len(npQ[q]), q)),
        ]:
            prefs = [sorted([q for q in range(nQ) if A14[v][q] > 0], key=keyfn) for v in range(14)]
            x, _, _ = scarf_solve(A14, [1] * 14, prefs)
            max_p = max(sum(x[q] for q in range(nQ) if A14[v][q] > 0) for v in range(14)) / sum(x)
            assert sum(x) == Fraction(1) and max_p == Fraction(1)
    # Cyclic Fano preference recovers exact 3/7 < 1/2!
    Q_by_x = {[u for u in Q if u < 7][0]: Q for Q in min_qks14}
    Qlist = [Q_by_x[x] for x in range(7)]
    A_cyc = [[1 if v in Q else 0 for Q in Qlist] for v in range(14)]
    prefs_cyc = [[v] for v in range(7)] + [[(z + 1) % 7, (z + 2) % 7, (z + 4) % 7] for z in range(7)]
    x_cyc, _, _ = scarf_solve(A_cyc, [1] * 14, prefs_cyc)
    max_p_cyc = max(sum(x_cyc[q] for q in range(7) if A_cyc[v][q] > 0) for v in range(14)) / sum(x_cyc)
    assert sum(x_cyc) == Fraction(7, 3) and max_p_cyc == Fraction(3, 7) < Fraction(1, 2)
    print("  PASS GKTY-14 (n=14, oriented sf, 0 disjoint QK pairs): all 4 global Scarf orders give maxP = 1; cyclic Fano gives maxP = 3/7 < 1/2")

def exact_bipartisan_eval(adj, mode):
    """Exact Fraction evaluation of Bipartisan-Pivot CL variants:
       mode in {'B1_StdCL', 'B2_KingCL', 'B_LocalKing'}."""
    n = len(adj)
    in_adj = [{u for u in range(n) if v in adj[u]} for v in range(n)]
    memo = {}
    non_lk_hits = [0]

    def npp_closed(v, S):
        r = {v} | (adj[v] & S)
        for u in (adj[v] & S):
            r |= (adj[u] & S)
        return r

    def solve(S):
        key = frozenset(S)
        if key in memo:
            return memo[key]
        if not S:
            memo[key] = {frozenset(): Fraction(1)}
            return memo[key]
        verts = sorted(S)
        k = len(verts)
        if k == 1:
            memo[key] = {frozenset(verts): Fraction(1)}
            return memo[key]
        M = [[(1 if verts[j] in adj[verts[i]] else 0) - (1 if verts[i] in adj[verts[j]] else 0)
              for j in range(k)] for i in range(k)]
        pi = solve_skew_exact(M)
        dist = {}
        for i, a in enumerate(verts):
            if pi[i] == 0:
                continue
            if mode == "B2_KingCL" and npp_closed(a, S) == S:
                Q = frozenset([a])
                dist[Q] = dist.get(Q, Fraction(0)) + pi[i]
                continue
            if mode == "B_LocalKing":
                in_strict = (in_adj[a] - adj[a]) & S
                if in_strict.issubset(npp_closed(a, S)):
                    Ma = S - {a} - adj[a] - in_adj[a]
                    sub = solve(Ma)
                    for Q, p in sub.items():
                        Qf = Q | {a}
                        dist[Qf] = dist.get(Qf, Fraction(0)) + pi[i] * p
                    continue
                else:
                    non_lk_hits[0] += 1
            rem = S - {a} - adj[a]
            sub = solve(rem)
            for Q, p in sub.items():
                Qf = (Q | {a}) if not (Q & in_adj[a]) else Q
                dist[Qf] = dist.get(Qf, Fraction(0)) + pi[i] * p
        assert sum(dist.values()) == Fraction(1)
        memo[key] = dist
        return dist

    dist = solve(set(range(n)))
    for Q in dist:
        assert is_quasi_kernel(adj, Q), f"Invalid QK {Q}!"
    p_np = [Fraction(0)] * n
    p_q = [Fraction(0)] * n
    for Q, prob in dist.items():
        npQ = set(Q)
        for u in Q:
            p_q[u] += prob
            npQ |= adj[u]
        for v in npQ:
            p_np[v] += prob
    return min(p_np), max(p_q), non_lk_hits[0]

def verify_target2_refutations():
    print("[3/4] Verifying Target 2: Exact Bipartisan-Pivot CL Refutations...")
    # B1_StdCL WLQK refutation at n=6
    adj_b1 = make_digraph(6, [(0,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,3),(3,0),(3,1),(4,0),(4,3),(5,2),(5,4)])
    w1, _, _ = exact_bipartisan_eval(adj_b1, "B1_StdCL")
    assert w1 == Fraction(0) < Fraction(1, 2)
    print(f"  PASS B1_StdCL WLQK refuted at n=6: min Pr[v in N^+[Q]] = {w1} < 1/2")

    # B1_StdCL FSQK refutation at n=4 (source-free)
    adj_b1f = make_digraph(4, [(0,3),(1,0),(1,2),(1,3),(2,0),(2,1),(2,3)])
    _, f1, _ = exact_bipartisan_eval(adj_b1f, "B1_StdCL")
    assert f1 == Fraction(1) > Fraction(1, 2)
    print(f"  PASS B1_StdCL FSQK refuted at n=4 (sf): max Pr[v in Q] = {f1} > 1/2")

    # B2_KingCL WLQK refutation at n=4
    adj_b2 = make_digraph(4, [(0,1),(2,1),(2,3),(3,0),(3,1),(3,2)])
    w2, _, _ = exact_bipartisan_eval(adj_b2, "B2_KingCL")
    assert w2 == Fraction(0) < Fraction(1, 2)
    print(f"  PASS B2_KingCL WLQK refuted at n=4: min Pr[v in N^+[Q]] = {w2} < 1/2")

    # B_LocalKing Hybrid fallback refutation on 8-vertex digraph
    adj_gen8 = make_digraph(8, [(0,2),(0,4),(1,2),(2,0),(2,7),(3,0),(3,6),(4,1),(4,3),(4,6),(4,7),(5,0),(5,4),(5,7),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(7,5),(7,6)])
    w_gen8, _, hits = exact_bipartisan_eval(adj_gen8, "B_LocalKing")
    assert hits > 0 and w_gen8 == Fraction(1, 3) < Fraction(1, 2)
    print(f"  PASS B_LocalKing Hybrid refuted at n=8: min WLQK = {w_gen8} < 1/2 (non-local-king hits={hits})")

def build_substitution(outer_adj, inner_adjs):
    """Digraph composition outer_adj[inner_adjs[0], ..., inner_adjs[k-1]]."""
    offsets = []
    tot = 0
    for g in inner_adjs:
        offsets.append(tot)
        tot += len(g)
    arcs = []
    for i, g in enumerate(inner_adjs):
        off = offsets[i]
        for u in range(len(g)):
            for v in g[u]:
                arcs.append((off + u, off + v))
    for i in range(len(outer_adj)):
        for j in outer_adj[i]:
            for u in range(len(inner_adjs[i])):
                for v in range(len(inner_adjs[j])):
                    arcs.append((offsets[i] + u, offsets[j] + v))
    return make_digraph(tot, arcs)

def verify_target3_quasitransitive():
    print("[4/4] Verifying Target 3: Unconditional Quasi-Transitive Plain WLQK Theorem...")
    E2 = make_digraph(2, [])
    E3 = make_digraph(3, [])
    K2_digon = make_digraph(2, [(0, 1), (1, 0)])
    P2 = make_digraph(2, [(0, 1)])
    C3 = cycle_digraph(3)
    P7 = paley7()

    qt_graphs = [
        ("C3", C3),
        ("Paley7", P7),
        ("C3[E2,K2_digon,C3]", build_substitution(C3, [E2, K2_digon, C3])),
        ("P2[Paley7,E3]", build_substitution(P2, [P7, E3])),
        ("K2_digon[C3,P2]", build_substitution(K2_digon, [C3, P2])),
        ("C3[E2,E2,E2]", build_substitution(C3, [E2, E2, E2])),
        ("C3[P2,K2_digon,E2]", build_substitution(C3, [P2, K2_digon, E2])),
    ]
    # Generate 25 random quasi-transitive digraphs by Bang-Jensen-Huang recursive substitution!
    rng = random.Random(2026)
    def rand_semicomplete(k):
        arcs = []
        for u in range(k):
            for v in range(u + 1, k):
                r = rng.randint(0, 2)
                if r == 0: arcs.append((u, v))
                elif r == 1: arcs.append((v, u))
                else: arcs.extend([(u, v), (v, u)])
        return make_digraph(k, arcs)
    def rand_transitive(k):
        # Random poset orientation
        arcs = []
        adj = [set() for _ in range(k)]
        for u in range(k):
            for v in range(u + 1, k):
                if rng.random() < 0.5:
                    adj[u].add(v)
        # Transitive closure
        for m in range(k):
            for u in range(k):
                if m in adj[u]:
                    adj[u] |= adj[m]
        return adj
    for t in range(25):
        k = rng.randint(2, 4)
        outer = rand_semicomplete(k) if t % 2 == 0 else rand_transitive(k)
        inners = []
        for i in range(k):
            sz = rng.randint(1, 3)
            # If vertex i participates in a digon in outer, inner must be semicomplete to stay quasi-transitive
            in_digon = any((j in outer[i] and i in outer[j]) for j in range(k))
            if in_digon:
                inners.append(rand_semicomplete(sz))
            else:
                choice = rng.randint(0, 2)
                if choice == 0:
                    inners.append(make_digraph(sz, []))
                elif choice == 1:
                    inners.append(rand_semicomplete(sz))
                else:
                    inners.append(rand_transitive(sz))
        G = build_substitution(outer, inners)
        if is_quasi_transitive(G):
            qt_graphs.append((f"RandQT_{t}(n={len(G)})", G))

    min_seen = Fraction(1)
    for name, adj in qt_graphs:
        assert is_quasi_transitive(adj), f"{name} is not quasi-transitive!"
        w_val, _, nlk_hits = exact_bipartisan_eval(adj, "B_LocalKing")
        assert nlk_hits == 0, f"Local in-king lemma violated on {name}!"
        assert w_val >= Fraction(1, 2), f"Plain WLQK failed on {name}: {w_val}"
        if w_val < min_seen:
            min_seen = w_val
    print(f"  PASS All {len(qt_graphs)} quasi-transitive digraphs (incl. digons, up to n=10): "
          f"0 non-local-king hits, exact min WLQK = {min_seen} >= 1/2!")

if __name__ == "__main__":
    verify_target1_s1()
    verify_target1_s2()
    verify_target2_refutations()
    verify_target3_quasitransitive()
    print("\nALL EXACT FRACTION VERIFICATIONS PASSED!")
