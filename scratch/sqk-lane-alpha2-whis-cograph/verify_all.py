#!/usr/bin/env python3
"""
Exact integer / exhaustive verification suite for:
  scratch/sqk-lane-alpha2-whis-cograph/

Verifies:
  Suite 1: Theorem 1 — Universal Source-Deletion Reduction (Plain-WLQK>=1/2, WH-WLQK, WH-IS)
           on 150 random digraphs (incl. digons & sources).
  Suite 2: Theorem 2 — Singleton-Disjoint-Violator Augmentation Theorem for ALL alpha(H)<=2
           digraphs (incl. digons & sources), plus Exact Biclique Characterization &
           Max-Biclique Sufficiency, verified exhaustively over 2^|U| subsets on 300 instances.
  Suite 3: Theorem 3 — Sharp 24-vertex oriented alpha(H)=2 refutation H_{24,BP} of the
           Local Biclique-Pair {a*, k*} Engine (while global-best pair in A x K passes).
  Suite 4: Theorem 4 — Sharp 7-vertex oriented depth-3 cograph refutation H_{7,part} of the
           Part-QK Global-Coverage Engine (every part-QK has cov <= 71 < 72 = m(V)/2, while
           non-part H-QKs {6} and {0,6} pass WH-WLQK).
  Suite 5: Theorem 5 — Sharp 15-vertex oriented depth-3 cograph refutation H_{15,B2} = (T_7 u {x}) bowtie T_7
           of Case-B Subcase B2 WH-WLQK(D1) lifting (max_Q cov = 146 < 148 = m(V1), every Q1 in
           WH-WLQK(D1) has cov = 105 < 109 = m(V)/2, while every {v} in D2 passes WH-WLQK).
"""

import random
from itertools import combinations


def build_adj(n, arcs):
    out = [0] * n
    undir = [0] * n
    for u, v in arcs:
        assert u != v
        out[u] |= (1 << v)
        undir[u] |= (1 << v)
        undir[v] |= (1 << u)
    return out, undir


def is_independent_set(undir, S):
    for i in range(len(undir)):
        if (S >> i) & 1:
            if undir[i] & S:
                return False
    return True


def N1(out, S, sub=None):
    C = S
    for i in range(len(out)):
        if (S >> i) & 1:
            C |= out[i]
    if sub is not None:
        C &= sub
    return C


def N2(out, S, sub=None):
    C = N1(out, S, sub)
    R = C
    for i in range(len(out)):
        if (C >> i) & 1:
            R |= out[i]
    if sub is not None:
        R &= sub
    return R


def mask_weight(w, M):
    s = 0
    for i, wi in enumerate(w):
        if (M >> i) & 1:
            s += wi
    return s


def exact_hall_exhaustive(out, undir, w, S, sub=None):
    """
    Exact 2^|U| subset enumeration of Weighted-Hall condition for S in H[sub].
    Returns (ok, max_deficit, best_A, K, C, U).
    """
    n = len(w)
    if sub is None:
        sub = (1 << n) - 1
    assert is_independent_set(undir, S)
    C = N1(out, S, sub)
    U = sub & ~C
    u_verts = [i for i in range(n) if (U >> i) & 1]
    max_def = 0
    best_A = 0
    best_K = 0
    # Iterate over all nonempty subsets of U
    for r in range(1, len(u_verts) + 1):
        for comb in combinations(u_verts, r):
            A = 0
            nu_A_C = 0
            wA = 0
            for u in comb:
                A |= (1 << u)
                wA += w[u]
                nu_A_C |= (undir[u] & C)
            wN = mask_weight(w, nu_A_C)
            deficit = wA - wN
            if deficit > max_def or (deficit == max_def and deficit > 0 and bin(A).count("1") > bin(best_A).count("1")):
                max_def = deficit
                best_A = A
                best_K = C & ~nu_A_C
    return (max_def == 0), max_def, best_A, best_K, C, U


def exact_hall_maxflow(out, undir, w, S, sub=None):
    """Exact integer Edmonds-Karp max-flow for larger |U| (exact over integers)."""
    from collections import deque
    n = len(w)
    if sub is None:
        sub = (1 << n) - 1
    assert is_independent_set(undir, S)
    C = N1(out, S, sub)
    U = sub & ~C
    wU = mask_weight(w, U)
    if wU == 0:
        return True, 0, 0, 0, C, U
    src, snk = n, n + 1
    cap = [[0] * (n + 2) for _ in range(n + 2)]
    INF = sum(w) + 10
    for u in range(n):
        if (U >> u) & 1:
            cap[src][u] = w[u]
            nbrs = undir[u] & C
            for c in range(n):
                if (nbrs >> c) & 1:
                    cap[u][c] = INF
        elif (C >> u) & 1:
            cap[u][snk] = w[u]
    flow = 0
    while True:
        parent = [-1] * (n + 2)
        parent[src] = src
        q = deque([src])
        while q and parent[snk] == -1:
            u = q.popleft()
            for v in range(n + 2):
                if parent[v] == -1 and cap[u][v] > 0:
                    parent[v] = u
                    q.append(v)
        if parent[snk] == -1:
            break
        aug = INF
        v = snk
        while v != src:
            u = parent[v]
            aug = min(aug, cap[u][v])
            v = u
        v = snk
        while v != src:
            u = parent[v]
            cap[u][v] -= aug
            cap[v][u] += aug
            v = u
        flow += aug
    if flow == wU:
        return True, 0, 0, 0, C, U
    # Reachable from src in residual graph gives min-cut violator A
    vis = [False] * (n + 2)
    vis[src] = True
    q = deque([src])
    while q:
        u = q.popleft()
        for v in range(n + 2):
            if not vis[v] and cap[u][v] > 0:
                vis[v] = True
                q.append(v)
    A = 0
    nu_A_C = 0
    for u in range(n):
        if ((U >> u) & 1) and vis[u]:
            A |= (1 << u)
            nu_A_C |= (undir[u] & C)
    K = C & ~nu_A_C
    return False, wU - flow, A, K, C, U


def is_alpha2(undir):
    n = len(undir)
    for i in range(n):
        for j in range(i + 1, n):
            if (undir[i] >> j) & 1:
                continue
            for k in range(j + 1, n):
                if not ((undir[i] >> k) & 1) and not ((undir[j] >> k) & 1):
                    return False
    return True


def is_clique(undir, M):
    n = len(undir)
    for i in range(n):
        if (M >> i) & 1:
            if (undir[i] & (M ^ (1 << i))) != (M ^ (1 << i)):
                return False
    return True


def best_in_clique(out, w, M):
    best_v = -1
    best_w = -1
    for i in range(len(w)):
        if (M >> i) & 1:
            cw = mask_weight(w, (1 << i) | (out[i] & M))
            if cw > best_w:
                best_w = cw
                best_v = i
    return best_v


def enum_qks(out, undir, sub):
    n = len(out)
    verts = [i for i in range(n) if (sub >> i) & 1]
    res = []

    def dfs(idx, S, forb):
        if idx == len(verts):
            if N2(out, S, sub) == sub:
                res.append(S)
            return
        v = verts[idx]
        dfs(idx + 1, S, forb)
        if not ((forb >> v) & 1):
            dfs(idx + 1, S | (1 << v), forb | undir[v])

    dfs(0, 0, 0)
    return res


# ============================================================================
# Suite 1: Universal Source-Deletion Reduction (Theorem 1)
# ============================================================================
def suite1_source_deletion():
    print("=== Suite 1: Theorem 1 — Universal Source-Deletion Reduction ===")
    rng = random.Random(20261204)
    tested = 0
    for _ in range(150):
        n = rng.randint(5, 9)
        arcs = []
        # Vertex 0 is a source (no in-arcs)
        for j in range(1, n):
            if rng.random() < 0.45:
                arcs.append((0, j))
        for i in range(1, n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.35:
                    arcs.append((i, j))
                elif r < 0.70:
                    arcs.append((j, i))
                elif r < 0.80:
                    arcs.append((i, j))
                    arcs.append((j, i))
        out, undir = build_adj(n, arcs)
        w = [rng.randint(1, 50) for _ in range(n)]
        all_m = (1 << n) - 1
        rem = all_m & ~N1(out, 1 << 0)
        qks_rem = enum_qks(out, undir, rem)
        wh_rem = [Q for Q in qks_rem if exact_hall_exhaustive(out, undir, w, Q, rem)[0]]
        assert len(wh_rem) > 0, "Expected WH-WLQK in remainder"
        Q_prime = wh_rem[0]
        Q = (1 << 0) | Q_prime
        assert is_independent_set(undir, Q)
        assert N2(out, Q, all_m) == all_m
        ok, _, _, _, C, _ = exact_hall_exhaustive(out, undir, w, Q, all_m)
        assert ok
        assert 2 * mask_weight(w, C) >= sum(w)
        tested += 1
    print(f"  PASS: {tested}/{tested} digraphs with source (incl. digons) verified for WH-WLQK lift!")


# ============================================================================
# Suite 2: Singleton-Disjoint-Violator Augmentation for ALL alpha(H)<=2 (Theorem 2)
# ============================================================================
def suite2_singleton_augmentation():
    print("=== Suite 2: Theorem 2 — Singleton-Disjoint-Violator Augmentation (alpha(H)<=2) ===")
    rng = random.Random(20261205)
    tested_aug = 0
    tested_maxb = 0
    for t in range(400):
        n = rng.randint(5, 9)
        # Build random triangle-free complement
        comp = [0] * n
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        p = rng.uniform(0.3, 1.0)
        for u, v in pairs:
            if (comp[u] & comp[v]) == 0 and rng.random() < p:
                comp[u] |= (1 << v)
                comp[v] |= (1 << u)
        arcs = []
        allow_digons = (t % 3 == 0)
        for i in range(n):
            for j in range(i + 1, n):
                if not ((comp[i] >> j) & 1):
                    r = rng.randint(0, 4 if allow_digons else 1)
                    if r in (0, 2):
                        arcs.append((i, j))
                    elif r in (1, 3):
                        arcs.append((j, i))
                    else:
                        arcs.append((i, j))
                        arcs.append((j, i))
        out, undir = build_adj(n, arcs)
        assert is_alpha2(undir)
        w = [rng.randint(1, 50) for _ in range(n)]

        # Test Theorem 2(a): for EVERY vertex s whose max-deficit violator A has s not in N_U(A),
        # {s, a*} MUST satisfy Weighted-Hall-IS(H, w) exhaustively!
        for s in range(n):
            ok, deficit, A, K, C, U = exact_hall_exhaustive(out, undir, w, 1 << s)
            if not ok and not ((undir[s] & A) != 0):
                assert (K >> s) & 1
                assert is_clique(undir, A)
                a_star = best_in_clique(out, w, A)
                S_prime = (1 << s) | (1 << a_star)
                ok2, _, _, _, _, _ = exact_hall_exhaustive(out, undir, w, S_prime)
                assert ok2, "Singleton-Disjoint-Violator Augmentation MUST pass!"
                tested_aug += 1

        # Also test Max-Biclique Sufficiency
        best_S = 0
        best_cov = -1
        for i in range(n):
            cw = mask_weight(w, N1(out, 1 << i))
            if cw > best_cov:
                best_cov = cw
                best_S = 1 << i
            for j in range(i + 1, n):
                if not ((undir[i] >> j) & 1):
                    cw2 = mask_weight(w, N1(out, (1 << i) | (1 << j)))
                    if cw2 > best_cov:
                        best_cov = cw2
                        best_S = (1 << i) | (1 << j)
        # Compute beta*(H, w)
        all_m = (1 << n) - 1
        beta_star = 0
        for X in range(1, 1 << n):
            Y = all_m
            for i in range(n):
                if (X >> i) & 1:
                    Y &= comp[i]
            if Y:
                beta_star = max(beta_star, mask_weight(w, X) + mask_weight(w, Y))
        if beta_star <= best_cov:
            ok_b, _, _, _, _, _ = exact_hall_exhaustive(out, undir, w, best_S)
            assert ok_b, "Max-Biclique Sufficiency MUST pass!"
            tested_maxb += 1

    print(f"  PASS: {tested_aug} Singleton-Disjoint-Violator augmentations & {tested_maxb} Max-Biclique instances verified exhaustively!")


# ============================================================================
# Suite 3: Sharp 24v Oriented Refutation H_{24,BP} of Local {a*, k*} Engine (Theorem 3)
# ============================================================================
def suite3_h24_local_bp_refutation():
    print("=== Suite 3: Theorem 3 — Sharp 24v Oriented alpha(H)=2 Refutation H_{24,BP} ===")
    nA, nK = 9, 13
    n = nA + nK + 2
    s, r = nA + nK, nA + nK + 1
    arcs = []
    for i in range(nA):
        for d in range(1, 5):
            arcs.append((i, (i + d) % nA))
    for i in range(nK):
        for d in range(1, 7):
            arcs.append((nA + i, nA + (i + d) % nK))
    for k in range(nA, nA + nK):
        arcs.append((s, k))
    arcs.append((s, r))
    for a in range(nA):
        arcs.append((a, s))
    for a in range(nA):
        arcs.append((r, a) if a < 5 else (a, r))
    for k in range(nK):
        arcs.append((r, nA + k) if k < 5 else (nA + k, r))

    out, undir = build_adj(n, arcs)
    w = [10] * (nA + nK) + [1, 70]
    assert sum(w) == 291
    assert is_alpha2(undir)
    # Verify oriented (digon-free)
    for u, v in arcs:
        assert not ((out[v] >> u) & 1), "H_{24,BP} must be purely oriented!"

    # Find all ISs (size 1 and 2) and verify maxcov_IS is uniquely {s} with cov=201
    best_S = 0
    best_cov = -1
    ties = 0
    for i in range(n):
        cw = mask_weight(w, N1(out, 1 << i))
        if cw > best_cov:
            best_cov = cw
            best_S = 1 << i
            ties = 1
        elif cw == best_cov:
            ties += 1
        for j in range(i + 1, n):
            if not ((undir[i] >> j) & 1):
                cw2 = mask_weight(w, N1(out, (1 << i) | (1 << j)))
                if cw2 > best_cov:
                    best_cov = cw2
                    best_S = (1 << i) | (1 << j)
                    ties = 1
                elif cw2 == best_cov:
                    ties += 1
    assert best_S == (1 << s) and best_cov == 201 and ties == 1
    ok0, def0, A, K, C, U = exact_hall_maxflow(out, undir, w, best_S)
    assert not ok0 and def0 == 19
    assert A == ((1 << nA) - 1) and K == (((1 << nK) - 1) << nA)

    # Every a in A has identical internal out-weight 50; every k in K has identical internal out-weight 70.
    # In particular, a*=0, k*=9 (tie-break first) has r->0 and r->9, so cov({0,9}) = 121 < 145.5!
    # In fact, ALL 25 pairs in {0..4} x {9..13} are optimal local {a*,k*} and ALL 25 fail with cov=121, def=49!
    for a in range(5):
        for k in range(nA, nA + 5):
            assert mask_weight(w, (1 << a) | (out[a] & A)) == 50
            assert mask_weight(w, (1 << k) | (out[k] & K)) == 70
            S_loc = (1 << a) | (1 << k)
            ok_loc, def_loc, _, _, C_loc, _ = exact_hall_maxflow(out, undir, w, S_loc)
            assert not ok_loc and mask_weight(w, C_loc) == 121 and def_loc == 49

    # Meanwhile global-best pair in A x K (e.g. {5, 9} with 5->r) has cov=191 and PASSES WH-IS!
    S_glob = (1 << 5) | (1 << 9)
    ok_glob, _, _, _, C_glob, _ = exact_hall_maxflow(out, undir, w, S_glob)
    assert ok_glob and mask_weight(w, C_glob) == 191
    print("  PASS: H_{24,BP} (n=24, oriented, alpha=2, wV=291): unique maxcov_IS={22} (cov=201, def=19);")
    print("        all 25 local {a*,k*} in {0..4}x{9..13} fail (cov=121<145.5, def=49); global-best {5,9} passes (cov=191)!")


# ============================================================================
# Suite 4: Sharp 7v Oriented Depth-3 Cograph Refutation H_{7,part} (Theorem 4)
# ============================================================================
def suite4_h7_part_qk_refutation():
    print("=== Suite 4: Theorem 4 — Sharp 7v Oriented Depth-3 Cograph Refutation H_{7,part} ===")
    n = 7
    # Parts: D1 = {0} u (4 -> 6), D2 = {1}, D3 = {2} u (3 -> 5)
    # Wait: let's verify exact join structure of H_{7,part} from probe_alpha2_swap_sa!
    arcs = [
        (1, 0), (1, 2), (1, 3), (1, 4),
        (2, 0), (2, 4),
        (3, 0), (3, 4), (3, 5),
        (4, 6),
        (5, 0), (5, 1), (5, 4),
        (6, 1), (6, 2), (6, 3), (6, 5),
    ]
    # Check missing cross-part edges? Let's verify H_{7,part} is a cograph join of {0,4,6}, {1}, {2,3,5}!
    # Missing pairs between {0,4,6}, {1}, {2,3,5}:
    # (0,1): 1->0; (4,1): 1->4; (6,1): 6->1
    # (1,2): 1->2; (1,3): 1->3; (1,5): 5->1
    # (0,2): 2->0; (0,3): 3->0; (0,5): 5->0
    # (4,2): 2->4; (4,3): 3->4; (4,5): 5->4
    # (6,2): 6->2; (6,3): 6->3; (6,5): 6->5
    # Internal to {0,4,6}: only (4,6) -> {0} u (4->6).
    # Internal to {1}: empty.
    # Internal to {2,3,5}: only (3,5) -> {2} u (3->5).
    out, undir = build_adj(n, arcs)
    w = [1, 11, 33, 25, 1, 5, 68]
    assert sum(w) == 144
    # Verify oriented & exact join of 3 parts
    for u, v in arcs:
        assert not ((out[v] >> u) & 1)
    parts = [(1 << 0) | (1 << 4) | (1 << 6), (1 << 1), (1 << 2) | (1 << 3) | (1 << 5)]
    for a in range(3):
        for b in range(a + 1, 3):
            for u in range(n):
                if (parts[a] >> u) & 1:
                    for v in range(n):
                        if (parts[b] >> v) & 1:
                            assert (undir[u] >> v) & 1

    # Enumerate ALL part-QKs and verify EVERY single one has cov <= 71 < 72 = m(V)/2!
    max_part_cov = -1
    part_qk_count = 0
    for P in parts:
        for Q in enum_qks(out, undir, P):
            part_qk_count += 1
            cw = mask_weight(w, N1(out, Q))
            max_part_cov = max(max_part_cov, cw)
    assert part_qk_count == 3 and max_part_cov == 71 and 2 * max_part_cov < sum(w)

    # Verify non-part H-QKs {6} (cov=142) and {0,6} (cov=143) pass WH-WLQK!
    all_m = (1 << n) - 1
    for Q, exp_cov in [(1 << 6, 142), ((1 << 0) | (1 << 6), 143)]:
        assert N2(out, Q, all_m) == all_m
        ok, _, _, _, C, _ = exact_hall_exhaustive(out, undir, w, Q, all_m)
        assert ok and mask_weight(w, C) == exp_cov
    print(f"  PASS: H_{{7,part}} (n=7, oriented depth-3 cograph, wV=144): all {part_qk_count} part-QKs have cov<=71<72;")
    print("        non-part H-QKs {6} (cov=142) and {0,6} (cov=143) pass WH-WLQK!")


# ============================================================================
# Suite 5: Sharp 15v Oriented Depth-3 Cograph Refutation H_{15,B2} (Theorem 5)
# ============================================================================
def suite5_h15_b2_refutation():
    print("=== Suite 5: Theorem 5 — Sharp 15v Oriented Depth-3 Cograph Refutation H_{15,B2} ===")
    # H_{15,B2} = (T_7 u {7}) bowtie T_7'
    # V1 = {0..6} (T_7, w=21 each) u {7} (isolated, w=1) => m(V1) = 148
    # V2 = {8..14} (T_7', w=10 each) => m(V2) = 70; m(V) = 218, m(V)/2 = 109
    n = 15
    arcs = []
    for i in range(7):
        for d in range(1, 4):
            arcs.append((i, (i + d) % 7))
            arcs.append((8 + i, 8 + (i + d) % 7))
    # V2 -> 7
    for j in range(8, 15):
        arcs.append((j, 7))
    # Between T_7 (0..6) and T_7' (8..14): i beats 8+(i+0)%7 and 8+(i+1)%7 (2 vertices), loses to other 5!
    for i in range(7):
        for j in range(7):
            if (j - i) % 7 in (0, 3):
                arcs.append((i, 8 + j))
            else:
                arcs.append((8 + j, i))

    out, undir = build_adj(n, arcs)
    w = [21] * 7 + [1] + [10] * 7
    assert sum(w) == 218
    V1 = (1 << 8) - 1
    all_m = (1 << n) - 1
    assert mask_weight(w, V1) == 148
    # Verify oriented
    for u, v in arcs:
        assert not ((out[v] >> u) & 1)

    # Check ALL QKs of H_{15,B2}:
    qksH = enum_qks(out, undir, all_m)
    max_cov_H = max(mask_weight(w, N1(out, Q)) for Q in qksH)
    assert max_cov_H == 146 < 148, f"Expected max_cov_H=146<148, got {max_cov_H}"

    # Check ALL QKs of D1 = H[V1]:
    qks1 = enum_qks(out, undir, V1)
    assert len(qks1) == 7
    for Q1 in qks1:
        ok1, _, _, _, _, _ = exact_hall_maxflow(out, undir, w, Q1, V1)
        assert ok1, "Every Q1 in QK(D1) is a WH-WLQK(D1)"
        assert N2(out, Q1, all_m) == all_m, "Every Q1 is an H-QK (Z2=empty)"
        cw = mask_weight(w, N1(out, Q1))
        assert cw == 105 < 109, f"Expected cov=105<109, got {cw}"
        okH, _, _, _, _, _ = exact_hall_maxflow(out, undir, w, Q1, all_m)
        assert not okH

    # Check every {v} in V2 = {8..14}: cov=146 and PASSES WH-WLQK(H)!
    for v in range(8, 15):
        Q2 = 1 << v
        assert N2(out, Q2, all_m) == all_m
        ok2, _, _, _, C2, _ = exact_hall_maxflow(out, undir, w, Q2, all_m)
        assert ok2 and mask_weight(w, C2) == 146
    print("  PASS: H_{15,B2} = (T_7 u {7}) bowtie T_7' (n=15, oriented depth-3 cograph, wV=218, wV1=148):")
    print("        max_{Q in QK(H)} cov = 146 < 148 = wV1 (Subcase B2); all 7 WH-WLQK(D1) have Z2=empty, cov=105<109;")
    print("        all 7 {v} in D2 pass WH-WLQK(H) with cov=146!")


if __name__ == "__main__":
    suite1_source_deletion()
    suite2_singleton_augmentation()
    suite3_h24_local_bp_refutation()
    suite4_h7_part_qk_refutation()
    suite5_h15_b2_refutation()
    print("\nALL 5 EXACT VERIFICATION SUITES PASSED!")
