#!/usr/bin/env python3
"""
Exact integer / exhaustive 2^|U| subset-enumeration verifier for all theorems and
counterexamples in scratch/sqk-lane-cograph-wlqk-whis/REPORT.md.
"""
import random
from collections import deque

def build_adj(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    und = [set() for _ in range(n)]
    for u, v in arcs:
        assert u != v, "Loopless required"
        out[u].add(v); inn[v].add(u)
        und[u].add(v); und[v].add(u)
    return out, inn, und

def closed_out(out, S):
    C = set(S)
    for u in S:
        C |= out[u]
    return C

def is_is(und, S):
    for u in S:
        if und[u] & S:
            return False
    return True

def is_qk(n, out, und, S):
    if not is_is(und, S):
        return False
    C = closed_out(out, S)
    return closed_out(out, C) == set(range(n))

def exact_hall_violators(n, out, und, w, S):
    """Exhaustive 2^|U| exact integer check of Weighted-Hall condition."""
    C = closed_out(out, S)
    U = sorted(set(range(n)) - C)
    best_def = 0
    viols = []
    for mask in range(1, 1 << len(U)):
        A = {U[i] for i in range(len(U)) if (mask >> i) & 1}
        nbrC = set()
        for a in A:
            nbrC |= (und[a] & C)
        d = sum(w[a] for a in A) - sum(w[c] for c in nbrC)
        if d > best_def:
            best_def = d
            viols = [A]
        elif d == best_def and d > 0:
            viols.append(A)
    if best_def == 0:
        return 0, set(), set(), []
    return best_def, set.intersection(*viols), set.union(*viols), viols

def is_strongly_connected(n, out):
    for s in range(n):
        vis = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in out[u]:
                if v not in vis:
                    vis.add(v); q.append(v)
        if len(vis) != n:
            return False
    return True

def det_lane56_maxdiff_strict(out, inn, und, w, A):
    R = set(A)
    I = set()
    steps = []
    while R:
        diffs = []
        for v in sorted(R):
            np = (out[v] | {v}) & R
            nm = inn[v] & R
            diffs.append((sum(w[x] for x in np) - sum(w[x] for x in nm), v))
        max_d = max(d for d, _ in diffs)
        ties = [v for d, v in diffs if d == max_d]
        steps.append((sorted(R), diffs, ties))
        v = ties[0]
        I.add(v)
        R -= ({v} | und[v])
    return I, steps

def test_theorem_1_G9_maxdiff():
    print("=== Suite 1: Theorem 1 — G9_maxdiff Deterministic Max-Diff Cycle ===")
    n = 9
    w = [2, 3, 3, 2, 3, 3, 2, 3, 3]
    arcs = [
        (0,2),(0,4),(0,6),(0,7),
        (1,0),(1,4),(1,5),
        (2,1),
        (3,0),(3,1),(3,5),(3,7),
        (4,3),(4,7),(4,8),
        (5,4),
        (6,1),(6,3),(6,4),(6,8),
        (7,1),(7,2),(7,6),
        (8,7),
    ]
    out, inn, und = build_adj(n, arcs)
    # Structural properties
    assert not any(u in out[v] for u in range(n) for v in out[u]), "Must be oriented (digon-free)"
    assert all(len(inn[u]) > 0 for u in range(n)), "Must be source-free"
    assert all(len(out[u]) > 0 for u in range(n)), "Must be sink-free"
    assert is_strongly_connected(n, out), "Must be strongly connected"
    # Check C3 symmetry (v -> (v+3)%9)
    arc_set = set(arcs)
    for u, v in arcs:
        assert ((u + 3) % 9, (v + 3) % 9) in arc_set
        assert w[u] == w[(u + 3) % 9]

    # Verify exact 3-cycle {1} -> {7} -> {4} -> {1}
    S = {1}
    expected = [{1}, {7}, {4}, {1}]
    for step in range(3):
        assert S == expected[step]
        d, minA, maxA, viols = exact_hall_violators(n, out, und, w, S)
        assert d == 2, f"Expected deficit 2, got {d}"
        assert minA == maxA and len(viols) == 1, "Unique max-deficit violator required"
        IA, peel_steps = det_lane56_maxdiff_strict(out, inn, und, w, minA)
        assert len(peel_steps) == 1 and len(peel_steps[0][2]) == 1, "Strictly unique max-diff peel required"
        # Check IA is maximal IS in H[A] and WH-IS of H[A]
        assert all((a in IA) or (und[a] & IA) for a in minA), "IA must be maximal in H[A]"
        A_list = sorted(minA)
        pos = {v: i for i, v in enumerate(A_list)}
        sub_arcs = [(pos[u], pos[v]) for u in A_list for v in out[u] if v in pos]
        so, si, su = build_adj(len(A_list), sub_arcs)
        sw = [w[v] for v in A_list]
        sub_IA = {pos[v] for v in IA}
        sd, _, _, _ = exact_hall_violators(len(A_list), so, su, sw, sub_IA)
        assert sd == 0, "IA must be a Weighted-Hall-IS of H[A]"
        assert 2 * sum(sw[x] for x in closed_out(so, sub_IA)) > sum(sw), "IA must satisfy Lemma 1 strictly"
        B = {u for u in S if any(u in und[a] for a in IA)}
        S = (S - B) | IA
    assert S == expected[3]

    # Confirm G9_maxdiff STILL satisfies Weighted-Hall-IS (e.g. S = {0, 5})
    wh_witness = None
    for mask in range(1, 1 << n):
        cand = {u for u in range(n) if (mask >> u) & 1}
        if is_is(und, cand):
            d, _, _, _ = exact_hall_violators(n, out, und, w, cand)
            if d == 0:
                wh_witness = sorted(cand)
                break
    assert wh_witness is not None, "G9_maxdiff must still satisfy Weighted-Hall-IS"
    print(f"  PASS: G9_maxdiff (n=9, |A|=24, w={w}) 3-cycle {{1}}->{{7}}->{{4}}->{{1}} verified; WH-IS exists: {wh_witness}")

def test_theorem_2_complete_multipartite():
    print("=== Suite 2: Theorem 2 — Complete Multipartite Digraphs (All k>=1, omega>=5) ===")
    rng = random.Random(20261204)
    tested = 0
    for t in range(200):
        k = rng.randint(2, 7)
        sizes = [rng.randint(1, 2 if k >= 6 else 3) for _ in range(k)]
        n = sum(sizes)
        if n > 12:
            sizes = [1] * (k - 2) + [2, 2]
            n = sum(sizes)
        parts = []
        idx = 0
        for sz in sizes:
            parts.append(set(range(idx, idx + sz)))
            idx += sz
        allow_digons = (t % 2 == 1)
        arcs = []
        for i in range(k):
            for j in range(i + 1, k):
                for u in parts[i]:
                    for v in parts[j]:
                        r = rng.randint(0, 4 if allow_digons else 1)
                        if r in (0, 2): arcs.append((u, v))
                        elif r in (1, 3): arcs.append((v, u))
                        else: arcs.append((u, v)); arcs.append((v, u))
        w = [0 if (t % 5 == 0 and rng.random() < 0.2) else rng.choice([1, 2, 10, 100, rng.randint(1, 50)]) for _ in range(n)]
        out, inn, und = build_adj(n, arcs)
        # Algorithm: pick part P maximizing (w(N^+[P]), |N^+[P]|)
        best_P = max(parts, key=lambda P: (sum(w[x] for x in closed_out(out, P)), len(closed_out(out, P))))
        assert is_qk(n, out, und, best_P), "Max-coverage part must be a QK!"
        d, _, _, _ = exact_hall_violators(n, out, und, w, best_P)
        assert d == 0, f"Max-coverage part failed Weighted-Hall-WLQK (deficit={d})!"
        assert 2 * sum(w[x] for x in closed_out(out, best_P)) >= sum(w)
        tested += 1
    print(f"  PASS: {tested}/200 complete multipartite digraphs (k=2..7, oriented & digons) verified exactly!")

def test_theorem_3_heavy_out_star_and_hall_is():
    print("=== Suite 3: Theorem 3 — Universal Heavy-Out-Star & Hall-IS Reductions ===")
    rng = random.Random(77777)
    tested = 0
    for t in range(150):
        n = rng.randint(5, 9)
        allow_digons = (t % 2 == 1)
        arcs = []
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.55:
                    r = rng.randint(0, 4 if allow_digons else 1)
                    if r in (0, 2): arcs.append((u, v))
                    elif r in (1, 3): arcs.append((v, u))
                    else: arcs.append((u, v)); arcs.append((v, u))
        out, inn, und = build_adj(n, arcs)
        w = [rng.randint(1, 30) for _ in range(n)]
        # Force vertex 0 to satisfy w[0] >= w(N^+(0))
        w[0] = sum(w[x] for x in out[0]) + rng.randint(0, 10)
        # Delete N^+[0]
        rem = sorted(set(range(n)) - closed_out(out, {0}))
        if not rem:
            Q = {0}
        else:
            pos = {v: i for i, v in enumerate(rem)}
            sub_arcs = [(pos[u], pos[v]) for u in rem for v in out[u] if v in pos]
            so, si, su = build_adj(len(rem), sub_arcs)
            sw = [w[v] for v in rem]
            # Find a WH-WLQK of H'
            Q_sub = None
            for mask in range(1, 1 << len(rem)):
                cand = {i for i in range(len(rem)) if (mask >> i) & 1}
                if is_qk(len(rem), so, su, cand):
                    d, _, _, _ = exact_hall_violators(len(rem), so, su, sw, cand)
                    if d == 0:
                        Q_sub = {rem[i] for i in cand}
                        break
            assert Q_sub is not None
            Q = Q_sub if (0 in closed_out(out, Q_sub)) else (Q_sub | {0})
        assert is_qk(n, out, und, Q), "Lifted Q must be a QK"
        d, _, _, _ = exact_hall_violators(n, out, und, w, Q)
        assert d == 0, f"Lifted Q failed WH-WLQK (deficit={d})"
        tested += 1
    print(f"  PASS: {tested}/150 Heavy-Out-Star Chvatal-Lovasz WH-WLQK lifts verified exactly!")

def test_theorem_4_caseB_and_H7B():
    print("=== Suite 4: Theorem 4 — Case-B Coverage Sufficiency & Sharp 7v Obstruction H_{7,B} ===")
    # Verify H_{7,B}: D1 = C3(0,1,2) u (3->4), V2 = (5->6), join between D1 and V2
    n = 7
    w = [50, 50, 50, 1, 1, 75, 75] # m(V1)=152 > 151 = m(V)/2
    arcs = [
        (0,1),(1,2),(2,0), # C3
        (3,4),             # K2 in D1
        (5,6),             # K2 in V2
        # Between D1 and V2: 4 -> {5,6}, {5,6} -> {0,1,2,3}
        (4,5),(4,6),
        (5,0),(5,1),(5,2),(5,3),
        (6,0),(6,1),(6,2),(6,3),
    ]
    out, inn, und = build_adj(n, arcs)
    assert not any(u in out[v] for u in range(n) for v in out[u]), "H_{7,B} must be oriented"
    V1 = {0, 1, 2, 3, 4}
    V2 = {5, 6}
    assert 2 * sum(w[u] for u in V1) > sum(w), "Must be Case B"
    # Check all Q1 in Q(D1)
    d1_arcs = [(u, v) for u, v in arcs if u in V1 and v in V1]
    o1, i1, u1 = build_adj(5, d1_arcs)
    w1 = w[:5]
    qks_d1 = []
    for mask in range(1, 1 << 5):
        cand = {u for u in range(5) if (mask >> u) & 1}
        if is_qk(5, o1, u1, cand):
            qks_d1.append(cand)
            C1 = closed_out(o1, cand)
            Z2 = V2 - closed_out(out, C1)
            assert Z2 == set(), f"Expected Z2=empty for Q1={cand}"
            cov_H = sum(w[x] for x in closed_out(out, cand))
            assert cov_H == 102 and 2 * cov_H < sum(w), f"Expected cov=102 < 151, got {cov_H}"
    assert len(qks_d1) == 3
    # Verify {0, 4} (non-QK WH-IS of D1) and {5} (in V2) are valid WH-WLQKs of H_{7,B}
    assert not is_qk(5, o1, u1, {0, 4})
    assert exact_hall_violators(5, o1, u1, w1, {0, 4})[0] == 0
    assert is_qk(n, out, und, {0, 4}) and exact_hall_violators(n, out, und, w, {0, 4})[0] == 0
    assert is_qk(n, out, und, {5}) and exact_hall_violators(n, out, und, w, {5})[0] == 0
    print("  PASS: H_{7,B} (n=7 oriented Case-B cograph) verified: all 3 QKs of D1 have Z2=empty, cov=102<151; {0,4} and {5} pass WH-WLQK!")

def test_theorem_5_alpha2_biclique():
    print("=== Suite 5: Theorem 5 — Biclique-Violator Structure for alpha(H) <= 2 ===")
    rng = random.Random(24680)
    checked_viols = 0
    for t in range(200):
        n = rng.randint(6, 10)
        comp = [set() for _ in range(n)]
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        rng.shuffle(pairs)
        for u, v in pairs[:rng.randint(1, len(pairs))]:
            if not (comp[u] & comp[v]):
                comp[u].add(v); comp[v].add(u)
        arcs = []
        for u in range(n):
            for v in range(u + 1, n):
                if v not in comp[u]:
                    r = rng.randint(0, 2)
                    if r == 0: arcs.append((u, v))
                    elif r == 1: arcs.append((v, u))
                    else: arcs.append((u, v)); arcs.append((v, u))
        w = [rng.choice([1, 10, 100, rng.randint(1, 50)]) for _ in range(n)]
        out, inn, und = build_adj(n, arcs)
        # Check all singletons & non-edges with w(C) >= w(V)/2
        cands = [{u} for u in range(n)] + [{u, v} for u in range(n) for v in comp[u] if u < v]
        for S in cands:
            C = closed_out(out, S)
            if 2 * sum(w[x] for x in C) < sum(w):
                continue
            d, minA, maxA, viols = exact_hall_violators(n, out, und, w, S)
            if d > 0:
                for A in [minA, maxA]:
                    nbrC = set()
                    for a in A: nbrC |= (und[a] & C)
                    K = C - nbrC
                    assert len(K) >= 1
                    # Both A and K must be cliques
                    for x in A:
                        for y in A:
                            if x != y: assert y in und[x]
                    for x in K:
                        for y in K:
                            if x != y: assert y in und[x]
                    checked_viols += 1
    print(f"  PASS: {checked_viols} Hall violators across 200 alpha(H)<=2 digraphs all have non-empty clique K and clique A!")

if __name__ == "__main__":
    test_theorem_1_G9_maxdiff()
    test_theorem_2_complete_multipartite()
    test_theorem_3_heavy_out_star_and_hall_is()
    test_theorem_4_caseB_and_H7B()
    test_theorem_5_alpha2_biclique()
    print("\nALL 5 EXACT VERIFICATION SUITES PASSED!")
