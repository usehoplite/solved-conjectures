#!/usr/bin/env python3
"""
Exact integer / Fraction independent verification suite for:
  scratch/sqk-lane-5col-3acyclic/REPORT.md

Verifies all theorems and sharp refutations with zero floating-point arithmetic:
  Suite 1: Theorems 1.1, 1.2, 1.3 (Inductive OKP Reduction, 3-OKP & 5-col Out-Boundary
           WLQK >= 1/2 Thresholds, Quantitative k-OKP >= 1/k & k-col >= 2/k bounds).
  Suite 2: Theorem 1.4 (Semicomplete n <= 6 Disjoint Pair-Covering / H^+ Two Disjoint QKs,
           incl. digons, + sharp refutation at 3-acyclic P_7^+ n = 14).
  Suite 3: Refutation 2.1 (n = 12 5-col oriented sf G12_Opt23_FSQK: Optimal-Thm-2.3
           family has 0 disjoint pairs and IS-supported FSQK = 2/3 > 1/2 on Q_0 = {0,6,8}).
  Suite 4: Refutations 2.2 & 2.3 (Optimal-Thm-2.3 Plain WLQK = 2/5 < 1/2 on 5-col
           oriented G15_Opt23_WLQK & source-free G20_Opt23_WLQK_SF; 3-OKP Thm 2.3
           Plain WLQK = 1/3 < 1/2 on 3-acyclic oriented G7_3Acyc_Thm23).
  Suite 5: Refutations 2.4 & 2.5 (n = 15 5-col K_{3^5} max C_3-free = 7 < 15/2;
           n = 8 3-col oriented sf G8_3Col_MinQK minimal QK with 0 disjoint QKs).
"""
from fractions import Fraction
import random


def make_digraph(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    return out, inn, (1 << n) - 1


def is_oriented(n, out):
    for u in range(n):
        for v in range(u + 1, n):
            if ((out[u] >> v) & 1) and ((out[v] >> u) & 1):
                return False
    return True


def is_source_free(n, inn):
    return all(inn[v] != 0 for v in range(n))


def closed_out(n, out, S):
    r = S
    for v in range(n):
        if (S >> v) & 1:
            r |= out[v]
    return r


def is_independent(n, out, S):
    for v in range(n):
        if ((S >> v) & 1) and (out[v] & S):
            return False
    return True


def is_qk(n, out, full, Q):
    if not is_independent(n, out, Q):
        return False
    n1 = closed_out(n, out, Q)
    n2 = closed_out(n, out, n1)
    return n2 == full


def enum_sub_qks(n, out, inn, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    res = []

    def dfs(idx, cur, forbid):
        if idx == len(verts):
            n1 = closed_out(n, out, cur) & mask
            n2 = closed_out(n, out, n1) & mask
            if n2 == mask:
                res.append(cur)
            return
        v = verts[idx]
        dfs(idx + 1, cur, forbid)
        if not ((forbid >> v) & 1):
            dfs(idx + 1, cur | (1 << v), forbid | out[v] | inn[v] | (1 << v))

    dfs(0, 0, 0)
    return res


def enum_out_kernels(n, out, inn, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    res = []

    def dfs(idx, cur, forbid):
        if idx == len(verts):
            if (closed_out(n, out, cur) & mask) == mask:
                res.append(cur)
            return
        v = verts[idx]
        dfs(idx + 1, cur, forbid)
        if not ((forbid >> v) & 1):
            dfs(idx + 1, cur | (1 << v), forbid | out[v] | inn[v] | (1 << v))

    dfs(0, 0, 0)
    return res


def is_acyclic_mask(n, out, mask):
    # Topological check via Kahn's algorithm on D[mask]
    verts = [v for v in range(n) if (mask >> v) & 1]
    indeg = {v: bin(sum(1 << u for u in verts if (out[u] >> v) & 1)).count("1") for v in verts}
    q = [v for v in verts if indeg[v] == 0]
    seen = 0
    while q:
        u = q.pop()
        seen += 1
        for v in verts:
            if (out[u] >> v) & 1:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return seen == len(verts)


def build_opt_thm23_5col(n, out, inn, col):
    full = (1 << n) - 1
    C = [0] * 5
    for i in range(n):
        C[col[i]] |= (1 << i)
    fam = set()
    for i in range(5):
        for j in range(i + 1, 5):
            A = C[i] | C[j]
            W = full & ~closed_out(n, out, A)
            for qw in enum_sub_qks(n, out, inn, W):
                remA = A & ~closed_out(n, out, qw)
                for k in enum_out_kernels(n, out, inn, remA):
                    Q = qw | k
                    assert is_qk(n, out, full, Q)
                    assert (closed_out(n, out, Q) & A) == A
                    fam.add(Q)
    return sorted(fam)


def suite_1_theorems_1_1_to_1_3():
    rng = random.Random(20261204)
    # Test Theorems 1.2 & 1.3 constructively with exact Fraction weights on random
    # 3-acyclic, 3-colorable, and 5-colorable digraphs (with digons & sources!)
    checked_3okp = 0
    checked_5col = 0
    for trial in range(60):
        n = 9
        col = [i % 3 for i in range(n)]
        arcs = []
        for u in range(n):
            for v in range(u + 1, n):
                if col[u] == col[v]:
                    if rng.random() < 0.4:
                        arcs.append((u, v))
                else:
                    r = rng.randrange(4)
                    if r == 0:
                        arcs.append((u, v))
                    elif r == 1:
                        arcs.append((v, u))
                    elif r == 2:
                        arcs.append((u, v))
                        arcs.append((v, u))
        out, inn, full = make_digraph(n, arcs)
        A = [sum(1 << i for i in range(n) if col[i] == c) for c in range(3)]
        for c in range(3):
            assert is_acyclic_mask(n, out, A[c])
        raw_w = [rng.randrange(1, 10) for _ in range(n)]
        tot = sum(raw_w)
        w = [Fraction(x, tot) for x in raw_w]
        # Verify Theorem 1.3: 3-OKP => WLQK >= 1/3
        best_cov = Fraction(0)
        for c in range(3):
            W = full & ~closed_out(n, out, A[c])
            M = closed_out(n, out, A[c]) & ~A[c]
            wA = sum(w[v] for v in range(n) if (A[c] >> v) & 1)
            wM = sum(w[v] for v in range(n) if (M >> v) & 1)
            wW = sum(w[v] for v in range(n) if (W >> v) & 1)
            qws = enum_sub_qks(n, out, inn, W)
            # Pick Q_W achieving >= 1/2 w(W) (guaranteed since D[W] is 2-acyclic!)
            good_qw = None
            for qw in qws:
                cov_w = closed_out(n, out, qw) & W
                if sum(w[v] for v in range(n) if (cov_w >> v) & 1) >= Fraction(1, 2) * wW:
                    good_qw = qw
                    break
            assert good_qw is not None
            remA = A[c] & ~closed_out(n, out, good_qw)
            ks = enum_out_kernels(n, out, inn, remA)
            assert ks
            Q = good_qw | ks[0]
            assert is_qk(n, out, full, Q)
            covQ = closed_out(n, out, Q)
            w_cov = sum(w[v] for v in range(n) if (covQ >> v) & 1)
            assert w_cov >= wA + Fraction(1, 2) * wW
            if wM <= wA:
                assert w_cov >= Fraction(1, 2)
                checked_3okp += 1
            if w_cov > best_cov:
                best_cov = w_cov
        assert best_cov >= Fraction(1, 3)

    # 5-colorable: verify Theorem 1.2(b) and Theorem 1.3 (>= 2/5)
    for trial in range(60):
        n = 10
        col = [i % 5 for i in range(n)]
        arcs = []
        for u in range(n):
            for v in range(u + 1, n):
                if col[u] == col[v]:
                    continue
                r = rng.randrange(5)
                if r == 0:
                    arcs.append((u, v))
                elif r == 1:
                    arcs.append((v, u))
                elif r == 2:
                    arcs.append((u, v))
                    arcs.append((v, u))
        out, inn, full = make_digraph(n, arcs)
        C = [sum(1 << i for i in range(n) if col[i] == c) for c in range(5)]
        raw_w = [rng.randrange(1, 10) for _ in range(n)]
        tot = sum(raw_w)
        w = [Fraction(x, tot) for x in raw_w]
        best_cov = Fraction(0)
        for i in range(5):
            for j in range(i + 1, 5):
                Aij = C[i] | C[j]
                W = full & ~closed_out(n, out, Aij)
                M = closed_out(n, out, Aij) & ~Aij
                wA = sum(w[v] for v in range(n) if (Aij >> v) & 1)
                wM = sum(w[v] for v in range(n) if (M >> v) & 1)
                wW = sum(w[v] for v in range(n) if (W >> v) & 1)
                # D[W] is 3-colorable => WLQK(D[W]) >= 2/3 w(W)
                qws = enum_sub_qks(n, out, inn, W)
                good_qw = None
                for qw in qws:
                    cov_w = closed_out(n, out, qw) & W
                    if sum(w[v] for v in range(n) if (cov_w >> v) & 1) >= Fraction(2, 3) * wW:
                        good_qw = qw
                        break
                assert good_qw is not None
                remA = Aij & ~closed_out(n, out, good_qw)
                ks = enum_out_kernels(n, out, inn, remA)
                assert ks
                Q = good_qw | ks[0]
                assert is_qk(n, out, full, Q)
                covQ = closed_out(n, out, Q)
                w_cov = sum(w[v] for v in range(n) if (covQ >> v) & 1)
                assert w_cov >= wA + Fraction(2, 3) * wW
                if wM <= Fraction(1, 4) + Fraction(1, 2) * wA:
                    assert w_cov >= Fraction(1, 2)
                    checked_5col += 1
                if w_cov > best_cov:
                    best_cov = w_cov
        assert best_cov >= Fraction(2, 5)

    assert checked_3okp > 0 and checked_5col > 0
    print(f"[PASS] Suite 1: Theorems 1.1-1.3 verified (3-OKP threshold hits={checked_3okp}, 5-col threshold hits={checked_5col}).")


def suite_2_semicomplete_and_p7plus():
    # 1. Verify Theorem 1.4 constructively on 200 random source-free semicomplete digraphs (n=3..6, incl. digons)
    rng = random.Random(777)
    for n in range(3, 7):
        tested = 0
        while tested < 60:
            arcs = []
            for u in range(n):
                for v in range(u + 1, n):
                    r = rng.randrange(3)
                    if r == 0:
                        arcs.append((u, v))
                    elif r == 1:
                        arcs.append((v, u))
                    else:
                        arcs.append((u, v))
                        arcs.append((v, u))
            out, inn, full = make_digraph(n, arcs)
            if not is_source_free(n, inn):
                continue
            tested += 1
            # Constructive proof: pick max-out-degree vertex u (king), then find disjoint king x with N^+[u] U N^+[x] = V
            u = max(range(n), key=lambda v: bin(out[v]).count("1"))
            assert is_qk(n, out, full, 1 << u)
            R = [v for v in range(n) if not ((closed_out(n, out, 1 << u) >> v) & 1)]
            assert len(R) <= 2
            if len(R) == 0:
                kings = [v for v in range(n) if v != u and is_qk(n, out, full, 1 << v)]
                assert len(kings) >= 1
                x = kings[0]
            elif len(R) == 1:
                x = R[0]
                assert is_qk(n, out, full, 1 << x)
            else:
                a, b = R
                x = a if ((out[a] >> b) & 1) else b
                assert is_qk(n, out, full, 1 << x)
            assert x != u
            assert (closed_out(n, out, 1 << u) | closed_out(n, out, 1 << x)) == full

    # 2. Verify sharp failure at P_7^+ (n=14, oriented, source-free, 3-acyclic, NO Two Disjoint QKs!)
    arcs_p7 = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    arcs_p7p = arcs_p7 + [(i, 7 + i) for i in range(7)]
    out, inn, full = make_digraph(14, arcs_p7p)
    assert is_oriented(14, out) and is_source_free(14, inn)
    # Explicit 3-acyclic partition of P_7^+: A0={0,1,2}, A1={3,4,5}, A2={6,7,8,9,10,11,12,13}
    A0 = (1 << 0) | (1 << 1) | (1 << 2)
    A1 = (1 << 3) | (1 << 4) | (1 << 5)
    A2 = full ^ A0 ^ A1
    assert is_acyclic_mask(14, out, A0) and is_acyclic_mask(14, out, A1) and is_acyclic_mask(14, out, A2)
    qks = enum_sub_qks(14, out, inn, full)
    assert len(qks) > 0
    disj_pairs = [(q1, q2) for i, q1 in enumerate(qks) for q2 in qks[i + 1:] if (q1 & q2) == 0]
    assert len(disj_pairs) == 0
    # Also check P_7 has 0 pair-covering QK pairs
    out7, inn7, full7 = make_digraph(7, arcs_p7)
    qks7 = enum_sub_qks(7, out7, inn7, full7)
    assert len(qks7) == 7
    assert all((closed_out(7, out7, q1) | closed_out(7, out7, q2)) != full7 for q1 in qks7 for q2 in qks7)
    print(f"[PASS] Suite 2: Theorem 1.4 (semicomplete n<=6, 240 digraphs incl. digons) & 3-acyclic P_7^+ (n=14, |Q|={len(qks)}, 0 disjoint pairs) verified.")


def suite_3_refutation_2_1():
    # G12_Opt23_FSQK: n=12, 5-colorable, oriented, source-free
    n = 12
    col = [i % 5 for i in range(n)]
    arcs = [
        (0,1),(0,4),(0,7),(0,9),(1,2),(1,8),(2,3),(2,4),(2,5),(2,11),(3,0),(3,1),
        (5,1),(5,3),(5,4),(6,4),(6,5),(6,7),(6,9),(7,1),(7,3),(7,4),(7,5),(8,2),
        (8,7),(8,9),(8,10),(8,11),(9,2),(9,3),(10,1),(10,4),(10,6),(10,7),(11,10)
    ]
    for u, v in arcs:
        assert col[u] != col[v]
    out, inn, full = make_digraph(n, arcs)
    assert is_oriented(n, out) and is_source_free(n, inn)

    all_qks = enum_sub_qks(n, out, inn, full)
    all_disj = sum(1 for i, q1 in enumerate(all_qks) for q2 in all_qks[i + 1:] if (q1 & q2) == 0)
    assert len(all_qks) == 20 and all_disj == 90

    fam = build_opt_thm23_5col(n, out, inn, col)
    assert len(fam) == 6
    fam_disj = sum(1 for i, q1 in enumerate(fam) for q2 in fam[i + 1:] if (q1 & q2) == 0)
    assert fam_disj == 0

    Q0 = (1 << 0) | (1 << 6) | (1 << 8)
    assert is_independent(n, out, Q0) and is_qk(n, out, full, Q0)
    min_wt = min(Fraction(bin(q & Q0).count("1"), 3) for q in fam)
    assert min_wt == Fraction(2, 3) > Fraction(1, 2)
    print(f"[PASS] Suite 3: Refutation 2.1 (G12_Opt23_FSQK: |Opt-Thm23|=6, 0 disj pairs, IS-FSQK=2/3 > 1/2 on Q_0={{0,6,8}}) verified.")


def suite_4_refutations_2_2_and_2_3():
    # Refutation 2.2(a): G15_Opt23_WLQK (n=15, 5-col, oriented, with sources)
    n15 = 15
    col15 = [i % 5 for i in range(n15)]
    arcs15 = []
    for i in range(5):
        for a in range(5):
            if a != i:
                arcs15.append((5 + i, a))
                arcs15.append((10 + i, 5 + a))
    out15, inn15, full15 = make_digraph(n15, arcs15)
    assert is_oriented(n15, out15)
    fam15 = build_opt_thm23_5col(n15, out15, inn15, col15)
    w15 = [Fraction(1, 5)] * 5 + [Fraction(0)] * 10
    max15 = max(sum(w15[v] for v in range(n15) if (closed_out(n15, out15, q) >> v) & 1) for q in fam15)
    assert len(fam15) == 10 and max15 == Fraction(2, 5) < Fraction(1, 2)
    # Full Q(D) achieves weight 1 via {0,1,2,3,4,10,11,12,13,14}
    Q_good15 = sum(1 << v for v in [0, 1, 2, 3, 4, 10, 11, 12, 13, 14])
    assert is_qk(n15, out15, full15, Q_good15)
    assert sum(w15[v] for v in range(n15) if (closed_out(n15, out15, Q_good15) >> v) & 1) == Fraction(1)

    # Refutation 2.2(b): G20_Opt23_WLQK_SF (n=20, 5-col, oriented, SOURCE-FREE)
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    col20 = [i % 5 for i in range(10)]
    arcs20 = [(5 + i, a) for i in range(5) for a in range(5) if a != i]
    for idx, (i, j) in enumerate(pairs):
        uid = 10 + idx
        others = [k for k in range(5) if k != i and k != j]
        c_u, in_v = others[0], others[1]
        col20.append(c_u)
        arcs20.append((in_v, uid))
        for a in range(5):
            if a != c_u:
                arcs20.append((uid, 5 + a))
    out20, inn20, full20 = make_digraph(20, arcs20)
    assert is_oriented(20, out20) and is_source_free(20, inn20)
    for u, v in arcs20:
        assert col20[u] != col20[v]
    fam20 = build_opt_thm23_5col(20, out20, inn20, col20)
    w20 = [Fraction(1, 5)] * 5 + [Fraction(0)] * 15
    max20 = max(sum(w20[v] for v in range(20) if (closed_out(20, out20, q) >> v) & 1) for q in fam20)
    assert len(fam20) == 10 and max20 == Fraction(2, 5) < Fraction(1, 2)
    # Full Q(D) achieves weight 4/5 via Q = {5, 0} U {u_p not dominated by 0 or adjacent to 5}? Check explicit Q:
    # Actually {5, 6} is independent (both x_0, x_1? No, x_0, x_1 have no arcs between them!)
    # Check Q = {5, 6, 7, 8, 9} (all five x_i's!)
    Qx = sum(1 << (5 + i) for i in range(5))
    assert is_qk(20, out20, full20, Qx)
    assert sum(w20[v] for v in range(20) if (closed_out(20, out20, Qx) >> v) & 1) == Fraction(1)

    # Refutation 2.3: G7_3Acyc_Thm23 (n=7, 3-acyclic, oriented)
    n7 = 7
    col7 = [i % 3 for i in range(n7)]
    arcs7 = [(0,1),(0,6),(1,3),(1,5),(2,1),(2,3),(2,4),(3,6),(4,0),(4,3),(4,6),(5,0),(5,3),(6,2),(6,5)]
    out7, inn7, full7 = make_digraph(n7, arcs7)
    assert is_oriented(n7, out7) and is_source_free(n7, inn7)
    A7 = [sum(1 << i for i in range(n7) if col7[i] == c) for c in range(3)]
    for c in range(3):
        assert is_acyclic_mask(n7, out7, A7[c])
    fam7 = set()
    for c in range(3):
        W = full7 & ~closed_out(n7, out7, A7[c])
        for qw in enum_sub_qks(n7, out7, inn7, W):
            remA = A7[c] & ~closed_out(n7, out7, qw)
            for k in enum_out_kernels(n7, out7, inn7, remA):
                Q = qw | k
                assert is_qk(n7, out7, full7, Q)
                fam7.add(Q)
    w7 = [Fraction(1, 3) if v in (0, 1, 5) else Fraction(0) for v in range(n7)]
    max7_fam = max(sum(w7[v] for v in range(n7) if (closed_out(n7, out7, q) >> v) & 1) for q in fam7)
    assert max7_fam == Fraction(1, 3) < Fraction(1, 2)
    all_qks7 = enum_sub_qks(n7, out7, inn7, full7)
    max7_all = max(sum(w7[v] for v in range(n7) if (closed_out(n7, out7, q) >> v) & 1) for q in all_qks7)
    assert max7_all >= Fraction(2, 3)
    print(f"[PASS] Suite 4: Refutations 2.2 (G15 & sf G20 Opt-Thm23 WLQK=2/5 vs ALL-QK=1) & 2.3 (G7 3-acyclic Thm23 WLQK=1/3 vs ALL-QK={max7_all}) verified.")


def suite_5_refutations_2_4_and_2_5():
    # Refutation 2.4: n=15 5-colorable oriented K_{3^5} with exact max C_3-free size = 7 (< 15/2)
    n15 = 15
    col15 = [i % 5 for i in range(n15)]
    arcs15 = [
        (0,3),(0,6),(0,8),(0,9),(1,0),(1,2),(1,3),(1,4),(1,9),(1,10),(1,13),(1,14),
        (2,0),(2,3),(2,5),(2,9),(2,10),(2,11),(2,14),(3,4),(3,5),(3,7),(3,9),(3,10),
        (4,0),(4,2),(4,7),(5,1),(5,4),(5,8),(5,12),(5,14),(6,2),(6,3),(6,4),(6,5),
        (6,14),(7,0),(7,1),(7,5),(7,6),(7,8),(7,10),(7,11),(8,1),(8,2),(8,4),(8,6),
        (8,9),(8,10),(8,11),(8,12),(8,14),(9,5),(9,6),(9,7),(9,10),(9,12),(10,4),
        (10,6),(10,11),(10,14),(11,0),(11,3),(11,4),(11,5),(11,9),(11,12),(11,14),
        (12,0),(12,1),(12,3),(12,4),(12,6),(12,10),(13,0),(13,2),(13,4),(13,5),
        (13,6),(13,7),(13,9),(13,10),(13,11),(13,12),(14,0),(14,3),(14,7),(14,12),(14,13)
    ]
    for u, v in arcs15:
        assert col15[u] != col15[v]
    out15, inn15, _ = make_digraph(n15, arcs15)
    assert is_oriented(n15, out15) and is_source_free(n15, inn15)
    best = [0]

    def dfs_c3(idx, cur, sz):
        if sz + (n15 - idx) <= best[0]:
            return
        if idx == n15:
            best[0] = sz
            return
        ov = out15[idx] & cur
        iv = inn15[idx] & cur
        bad = False
        m = ov
        while m:
            lsb = m & -m
            x = lsb.bit_length() - 1
            if out15[x] & iv:
                bad = True
                break
            m ^= lsb
        if not bad:
            dfs_c3(idx + 1, cur | (1 << idx), sz + 1)
        dfs_c3(idx + 1, cur, sz)

    dfs_c3(0, 0, 0)
    assert best[0] == 7
    assert Fraction(best[0], n15) == Fraction(7, 15) < Fraction(1, 2)

    # Refutation 2.5: G8_3Col_MinQK (n=8, 3-col, oriented, source-free) has a minimal QK with 0 disjoint QKs
    n8 = 8
    col8 = [i % 3 for i in range(n8)]
    arcs8 = [(0,1),(0,2),(2,3),(2,4),(2,6),(3,1),(3,7),(5,4),(6,1),(6,4),(6,5),(6,7),(7,0),(7,2)]
    for u, v in arcs8:
        assert col8[u] != col8[v]
    out8, inn8, full8 = make_digraph(n8, arcs8)
    assert is_oriented(n8, out8) and is_source_free(n8, inn8)
    qks8 = enum_sub_qks(n8, out8, inn8, full8)
    min_qks8 = [q for q in qks8 if not any(q2 != q and (q2 & q) == q2 for q2 in qks8)]
    bad_min = [q for q in min_qks8 if all((q & q2) != 0 for q2 in qks8)]
    assert len(bad_min) >= 1
    disj8 = sum(1 for i, q1 in enumerate(qks8) for q2 in qks8[i + 1:] if (q1 & q2) == 0)
    assert disj8 > 0
    print(f"[PASS] Suite 5: Refutations 2.4 (5-col K_{{3^5}} max C_3-free = 7/15 < 1/2) & 2.5 (G8_3Col_MinQK: {len(bad_min)} minimal QK(s) with 0 disjoint QKs, total disj pairs={disj8}) verified.")


if __name__ == "__main__":
    suite_1_theorems_1_1_to_1_3()
    suite_2_semicomplete_and_p7plus()
    suite_3_refutation_2_1()
    suite_4_refutations_2_2_and_2_3()
    suite_5_refutations_2_4_and_2_5()
    print("ALL 5 SUITES PASSED.")
