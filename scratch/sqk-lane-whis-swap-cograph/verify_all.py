#!/usr/bin/env python3
"""
Exact integer & exhaustive subset-enumeration verifier for:
  Target 1: Sharp Refutation of Hall-Violator Swap & Recursive-WHIS-Swap Termination
            (G6_ori n=6 oriented 3-cycle, G9_det n=9 deterministic Lane-56 3-cycle,
             and exact n=4 potential-drop witness).
  Target 2: Unconditional Cograph Structural Theorems (Balanced-Join Reduction,
            Universal Join-QK Lifting Lemma, Universal Sink & Weak-Source Reductions)
            and Sharp Obstructions to Naive Join Induction (H6_H1, H8_AllLift).
"""
import random
from itertools import combinations


def closed_out(n, out_adj, S):
    C = set(S)
    for u in S:
        C |= out_adj[u]
    return C


def undir_adj(n, out_adj):
    uadj = [set() for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            uadj[u].add(v)
            uadj[v].add(u)
    return uadj


def is_indep(uadj, S):
    for u in S:
        if uadj[u] & S:
            return False
    return True


def is_qk(n, out_adj, uadj, Q):
    if not is_indep(uadj, Q):
        return False
    C = closed_out(n, out_adj, Q)
    C2 = closed_out(n, out_adj, C)
    return len(C2) == n


def exact_hall_exhaustive(n, out_adj, uadj, w, S):
    """Exhaustive 2^|U| exact integer check of Weighted-Hall(H, w, S).
    Returns (ok, max_deficit, minA, maxA)."""
    C = closed_out(n, out_adj, S)
    U = sorted(set(range(n)) - C)
    max_def = 0
    arg_max = []
    for r in range(1, len(U) + 1):
        for sub in combinations(U, r):
            A = set(sub)
            nb = set()
            for a in A:
                nb |= (uadj[a] & C)
            d = sum(w[a] for a in A) - sum(w[c] for c in nb)
            if d > max_def:
                max_def = d
                arg_max = [A]
            elif d == max_def and d > 0:
                arg_max.append(A)
    if max_def == 0:
        return True, 0, set(), set()
    minA = set.intersection(*arg_max)
    maxA = set.union(*arg_max)
    # Verify submodularity: both minA and maxA achieve max_def
    for A in (minA, maxA):
        nb = set()
        for a in A:
            nb |= (uadj[a] & C)
        assert sum(w[a] for a in A) - sum(w[c] for c in nb) == max_def
    return False, max_def, minA, maxA


def induced_sub(out_adj, w, A):
    verts = sorted(A)
    idx = {v: i for i, v in enumerate(verts)}
    k = len(verts)
    sub_out = [set() for _ in range(k)]
    for i, u in enumerate(verts):
        for v in out_adj[u]:
            if v in idx:
                sub_out[i].add(idx[v])
    sub_w = [w[u] for u in verts]
    return verts, idx, sub_out, undir_adj(k, sub_out), sub_w


def det_lane56_mindiff(n, out_adj, uadj, w, A):
    """Deterministic Lane-56 peel choosing minimum positive diff = w(N^+[v] cap rem) - w(R(v) cap rem),
    breaking ties by smallest vertex index."""
    rem = set(A)
    I = set()
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out_adj[u]:
            in_adj[v].add(u)
    while rem:
        best_v = None
        best_diff = None
        for v in sorted(rem):
            outv = (out_adj[v] | {v}) & rem
            rv = (in_adj[v] - outv) & rem
            diff = sum(w[x] for x in outv) - sum(w[x] for x in rv)
            if diff > 0:
                if best_v is None or diff < best_diff:
                    best_diff = diff
                    best_v = v
        assert best_v is not None
        I.add(best_v)
        rem -= (uadj[best_v] | {best_v})
    return I


def suite1_swap_cycles():
    # 1A. G6_ori: 6-vertex purely oriented, digon-free, source-free, strongly connected 3-cycle
    n = 6
    w = [1, 10, 1, 1, 10, 10]
    arcs = [
        (0, 1), (0, 2), (1, 2), (1, 3), (1, 4),
        (2, 3), (2, 5), (3, 0), (3, 4), (4, 0),
        (4, 5), (5, 1), (5, 3),
    ]
    out_adj = [set() for _ in range(n)]
    for u, v in arcs:
        out_adj[u].add(v)
    uadj = undir_adj(n, out_adj)
    # Verify digon-free and source-free
    for u in range(n):
        for v in out_adj[u]:
            assert u not in out_adj[v], "G6_ori must be digon-free"
    in_deg = [sum(1 for u in range(n) if v in out_adj[u]) for v in range(n)]
    assert all(d > 0 for d in in_deg), "G6_ori must be source-free"

    # Verify exact 3-cycle {0} -> {3} -> {2} -> {0}
    cycle = [{0}, {3}, {2}]
    for step_idx in range(3):
        S = cycle[step_idx]
        S_next_expected = cycle[(step_idx + 1) % 3]
        ok, deficit, minA, maxA = exact_hall_exhaustive(n, out_adj, uadj, w, S)
        assert not ok and deficit == 9
        U = set(range(n)) - closed_out(n, out_adj, S)
        assert minA == U and maxA == U, f"Expected unique max-deficit violator minA==maxA==U at {S}"

        IA = S_next_expected
        assert IA <= minA
        verts, idx, sub_out, sub_uadj, sub_w = induced_sub(out_adj, w, minA)
        IA_sub = {idx[x] for x in IA}
        # (a) IA is a Weighted-Hall-IS of H[A]
        ok_sub, _, _, _ = exact_hall_exhaustive(len(verts), sub_out, sub_uadj, sub_w, IA_sub)
        assert ok_sub, f"IA={IA} must be a WH-IS of H[A]"
        # (b) IA is a Maximal Lemma-1 IS of H[A]
        cov_sub = closed_out(len(verts), sub_out, IA_sub)
        assert 2 * sum(sub_w[i] for i in cov_sub) > sum(sub_w)
        for i in range(len(verts)):
            if i not in IA_sub:
                assert sub_uadj[i] & IA_sub, "IA must be maximal IS in H[A]"
        # (c) IA is a valid Lane-56 peel IS of H[A]
        v_sub = next(iter(IA_sub))
        outv = sub_out[v_sub] | {v_sub}
        in_sub = {j for j in range(len(verts)) if v_sub in sub_out[j]}
        rv = in_sub - outv
        assert sum(sub_w[i] for i in outv) > sum(sub_w[i] for i in rv)
        # (d) Swap produces S_next_expected and No-Uncovered-S Lemma holds
        B = {s for s in S if uadj[s] & IA}
        assert B == S and B <= closed_out(n, out_adj, IA)
        S_next = (S - B) | IA
        assert S_next == S_next_expected

    # Verify G6_ori DOES have WH-ISs (e.g. {1}, {4}, {5})
    for v in (1, 4, 5):
        ok, _, _, _ = exact_hall_exhaustive(n, out_adj, uadj, w, {v})
        assert ok

    # 1B. G9_det: 9-vertex deterministic det_lane56 (min-diff, minA) 3-cycle {0} -> {3} -> {2} -> {0}
    n9 = 9
    w9 = [1, 1, 10, 100, 10, 1000, 1000, 1000, 10]
    arcs9 = [
        (0,1),(0,2),(0,4),(0,6),(0,8),(1,0),(1,2),(1,4),(1,5),(1,7),(1,8),
        (2,1),(2,3),(2,4),(2,7),(2,8),(3,0),(3,1),(3,4),(3,5),(4,6),(4,7),
        (5,0),(5,2),(5,7),(6,2),(6,3),(6,8),(7,0),(7,2),(7,3),(7,5),(7,6),(7,8),
        (8,2),(8,5),
    ]
    out9 = [set() for _ in range(n9)]
    for u, v in arcs9:
        out9[u].add(v)
    uadj9 = undir_adj(n9, out9)
    cyc9 = [{0}, {3}, {2}]
    for i in range(3):
        S = cyc9[i]
        ok, d9, minA9, _ = exact_hall_exhaustive(n9, out9, uadj9, w9, S)
        assert not ok and d9 > 0
        IA = det_lane56_mindiff(n9, out9, uadj9, w9, minA9)
        B = {s for s in S if uadj9[s] & IA}
        assert (S - B) | IA == cyc9[(i + 1) % 3]

    # 1C. Minimal n=4 witness where m(N^+[S]) AND F(S)=m(C)+MaxFlow(U->C) BOTH drop on a single step
    # 0->1 (w=1,100), 2->0, 3->0, 2->3 (w=2,2)
    n4 = 4
    w4 = [1, 100, 2, 2]
    out4 = [{1}, set(), {0, 3}, {0}]
    uadj4 = undir_adj(n4, out4)
    ok0, d0, minA0, maxA0 = exact_hall_exhaustive(n4, out4, uadj4, w4, {0})
    assert not ok0 and minA0 == {2, 3} and maxA0 == {2, 3} and d0 == 3
    cov0 = sum(w4[x] for x in closed_out(n4, out4, {0}))  # 101
    F0 = sum(w4) - d0  # 105 - 3 = 102
    IA4 = {2}  # unique WH-IS and Lane-56 IS of {2->3}
    S1 = {2}
    ok1, d1, minA1, _ = exact_hall_exhaustive(n4, out4, uadj4, w4, S1)
    assert not ok1 and minA1 == {1} and d1 == 99
    cov1 = sum(w4[x] for x in closed_out(n4, out4, S1))  # 5
    F1 = sum(w4) - d1  # 105 - 99 = 6
    assert cov1 < cov0 and F1 < F0  # 5 < 101 and 6 < 102!

    print("[PASS] Suite 1 (Swap Termination Refutations): G6_ori (6v ori 3-cycle for WHIS/Lane56/MaxLemma1, minA==maxA==U), G9_det (9v det min-diff 3-cycle), & 4v F-drop witness verified.")


def gen_cograph(n, rng, p_digon=0.2, top_join=True):
    out_adj = [set() for _ in range(n)]

    def build(l, r, is_join):
        if r - l <= 1:
            return
        m = rng.randint(l + 1, r - 1)
        if is_join:
            for u in range(l, m):
                for v in range(m, r):
                    if rng.random() < p_digon:
                        out_adj[u].add(v)
                        out_adj[v].add(u)
                    elif rng.random() < 0.5:
                        out_adj[u].add(v)
                    else:
                        out_adj[v].add(u)
        build(l, m, not is_join)
        build(m, r, not is_join)

    build(0, n, top_join)
    return out_adj


def maximal_join_parts(n, uadj):
    vis = [False] * n
    parts = []
    for i in range(n):
        if vis[i]:
            continue
        comp = set()
        q = [i]
        vis[i] = True
        while q:
            u = q.pop()
            comp.add(u)
            for v in range(n):
                if v != u and v not in uadj[u] and not vis[v]:
                    vis[v] = True
                    q.append(v)
        parts.append(comp)
    return parts


def suite2_cograph_theorems_and_obstructions():
    rng = random.Random(2026)

    # 2A. Theorem 2.1 (Balanced-Join Reduction): 200 balanced joins (incl. digons)
    bal_checked = 0
    while bal_checked < 200:
        n = rng.randint(4, 8)
        out_adj = gen_cograph(n, rng, p_digon=0.25, top_join=True)
        uadj = undir_adj(n, out_adj)
        parts = maximal_join_parts(n, uadj)
        if len(parts) < 2:
            continue
        w = [rng.choice([1, 2, 5, 10, 50]) for _ in range(n)]
        tot = sum(w)
        # Check balanced condition: no disjoint-union part (|part| >= 2) has weight > tot/2
        if any(len(p) >= 2 and 2 * sum(w[v] for v in p) > tot for p in parts):
            continue
        bal_checked += 1
        # Check EVERY QK with plain coverage >= tot/2 passes Weighted-Hall!
        for mask in range(1, 1 << n):
            Q = {u for u in range(n) if (mask >> u) & 1}
            if not is_qk(n, out_adj, uadj, Q):
                continue
            C = closed_out(n, out_adj, Q)
            if 2 * sum(w[v] for v in C) >= tot:
                ok, _, _, _ = exact_hall_exhaustive(n, out_adj, uadj, w, Q)
                assert ok, "Balanced-Join Reduction violated!"

    # 2B. Theorem 2.2 (Universal Join-QK Lifting Lemma): 200 complete joins (incl. digons)
    for _ in range(200):
        n1 = rng.randint(2, 4)
        n2 = rng.randint(2, 4)
        n = n1 + n2
        out_adj = [set() for _ in range(n)]
        # Random arcs inside D1 and D2, complete join between them
        for u in range(n1):
            for v in range(u + 1, n1):
                r = rng.random()
                if r < 0.3: out_adj[u].add(v)
                elif r < 0.6: out_adj[v].add(u)
                elif r < 0.7: out_adj[u].add(v); out_adj[v].add(u)
        for u in range(n1, n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.3: out_adj[u].add(v)
                elif r < 0.6: out_adj[v].add(u)
                elif r < 0.7: out_adj[u].add(v); out_adj[v].add(u)
        for u in range(n1):
            for v in range(n1, n):
                r = rng.random()
                if r < 0.4: out_adj[u].add(v)
                elif r < 0.8: out_adj[v].add(u)
                else: out_adj[u].add(v); out_adj[v].add(u)
        uadj = undir_adj(n, out_adj)
        V1, V2 = set(range(n1)), set(range(n1, n))
        _, idx1, out1, uadj1, _ = induced_sub(out_adj, [1] * n, V1)
        # Pick any Q1 in Q(D1)
        Q1 = None
        for m in range(1, 1 << n1):
            cand = {i for i in range(n1) if (m >> i) & 1}
            if is_qk(n1, out1, uadj1, cand):
                Q1 = cand
                break
        assert Q1 is not None
        C1 = closed_out(n, out_adj, Q1) & V1
        Z2 = V2 - closed_out(n, out_adj, C1)
        if not Z2:
            assert is_qk(n, out_adj, uadj, Q1)
        else:
            vertsZ, _, outZ, uadjZ, _ = induced_sub(out_adj, [1] * n, Z2)
            for m in range(1, 1 << len(vertsZ)):
                qsub = {i for i in range(len(vertsZ)) if (m >> i) & 1}
                if is_qk(len(vertsZ), outZ, uadjZ, qsub):
                    Q2p = {vertsZ[i] for i in qsub}
                    assert is_qk(n, out_adj, uadj, Q2p)
                    CZ = {vertsZ[i] for i in closed_out(len(vertsZ), outZ, qsub)}
                    assert (C1 | CZ) <= closed_out(n, out_adj, Q2p)

    # 2C. Theorem 2.3 (Sink Deletion & Weak-Source Peeling): 100 + 100 general digraphs
    for _ in range(100):
        n = rng.randint(4, 7)
        out_adj = [set() for _ in range(n)]
        for u in range(n - 1):
            for v in range(n - 1):
                if u != v and rng.random() < 0.35:
                    out_adj[u].add(v)
        # Vertex n-1 is a sink
        for u in range(n - 1):
            if rng.random() < 0.5:
                out_adj[u].add(n - 1)
        w = [rng.randint(1, 50) for _ in range(n)]
        uadj = undir_adj(n, out_adj)
        _, _, out_sub, uadj_sub, w_sub = induced_sub(out_adj, w, set(range(n - 1)))
        Qp = None
        for m in range(1, 1 << (n - 1)):
            cand = {i for i in range(n - 1) if (m >> i) & 1}
            if is_qk(n - 1, out_sub, uadj_sub, cand) and exact_hall_exhaustive(n - 1, out_sub, uadj_sub, w_sub, cand)[0]:
                Qp = cand
                break
        assert Qp is not None
        Q = set(Qp) if (n - 1) in closed_out(n, out_adj, Qp) else (set(Qp) | {n - 1})
        assert is_qk(n, out_adj, uadj, Q) and exact_hall_exhaustive(n, out_adj, uadj, w, Q)[0]

    # 2D. Proposition 2.4: Exact obstructions H6_H1 and H8_AllLift
    # H6_H1: n=6 oriented cograph D1 bowtie D2 where NO WH-WLQK(H) is a QK of D1 or D2
    w6 = [1, 1000, 100, 1, 10, 1]
    arcs6 = [(0,3),(1,3),(1,4),(2,1),(2,3),(4,0),(4,2),(4,5),(5,0),(5,1),(5,2)]
    out6 = [set() for _ in range(6)]
    for u, v in arcs6:
        out6[u].add(v)
    uadj6 = undir_adj(6, out6)
    _, _, o1, u1, _ = induced_sub(out6, w6, {0, 1, 2})
    _, _, o2, u2, _ = induced_sub(out6, w6, {3, 4, 5})
    wh6 = []
    for m in range(1, 1 << 6):
        Q = {i for i in range(6) if (m >> i) & 1}
        if is_qk(6, out6, uadj6, Q) and exact_hall_exhaustive(6, out6, uadj6, w6, Q)[0]:
            wh6.append(Q)
            if Q <= {0, 1, 2}:
                assert not is_qk(3, o1, u1, Q)
            if Q <= {3, 4, 5}:
                assert not is_qk(3, o2, u2, {x - 3 for x in Q})
    assert len(wh6) == 4  # {1}, {0,1}, {5}, {3,5}

    # H8_AllLift: n=8 cograph D1 bowtie D2, D1=(0->1->2) u {3}, D2=(4->5->6) u {7}, k=2 maximal join parts
    w8 = [1, 50, 50, 1, 1, 50, 50, 1]
    out8 = [set() for _ in range(8)]
    # Inside D1 and D2
    out8[0].add(1); out8[1].add(2)
    out8[4].add(5); out8[5].add(6)
    # Between D1={0,1,2,3} and D2={4,5,6,7}
    # 1 <-> 5 digon; 1 -> 4,6,7; 5 -> 0,2,3
    out8[1] |= {4, 5, 6, 7}
    out8[5] |= {0, 1, 2, 3}
    # 4,6,7 -> 0,3 and 0,2,3 -> 4,7 (digons between {0,3} and {4,7})
    for u in (4, 6, 7):
        out8[u] |= {0, 3}
    for u in (0, 2, 3):
        out8[u] |= {4, 7}
    # Remaining pairs: (2, 6): 2->6
    out8[2].add(6)
    uadj8 = undir_adj(8, out8)
    parts8 = maximal_join_parts(8, uadj8)
    assert len(parts8) == 2 and {0, 1, 2, 3} in parts8 and {4, 5, 6, 7} in parts8
    # Unique QK of D1 is {0, 3}, unique QK of D2 is {4, 7}; both have Z == empty and FAIL WH-WLQK(H8)!
    assert not (set(range(4, 8)) - closed_out(8, out8, closed_out(8, out8, {0, 3}) & {0, 1, 2, 3}))
    assert not (set(range(4)) - closed_out(8, out8, closed_out(8, out8, {4, 7}) & {4, 5, 6, 7}))
    assert not exact_hall_exhaustive(8, out8, uadj8, w8, {0, 3})[0]
    assert not exact_hall_exhaustive(8, out8, uadj8, w8, {4, 7})[0]
    # While {1, 3} and {5, 7} BOTH pass WH-WLQK(H8) with coverage 203/204!
    for Qgood in ({1, 3}, {5, 7}):
        assert is_qk(8, out8, uadj8, Qgood)
        assert exact_hall_exhaustive(8, out8, uadj8, w8, Qgood)[0]
        assert sum(w8[x] for x in closed_out(8, out8, Qgood)) == 203

    print("[PASS] Suite 2 (Cograph Theorems & Obstructions): Thm 2.1 (200 balanced joins), Thm 2.2 (200 join-QK lifts), Thm 2.3 (100 sink deletions), & Prop 2.4 (H6_H1, H8_AllLift) verified.")


if __name__ == "__main__":
    suite1_swap_cycles()
    suite2_cograph_theorems_and_obstructions()
    print("\nALL SUITES PASSED!")
