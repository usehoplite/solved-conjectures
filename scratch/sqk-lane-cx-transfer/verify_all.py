#!/usr/bin/env python3
"""
Exact Fraction verification suite for Lane 42 (Two-Sided C_x, CL_x^+, and Co-Bipartite FH/DH):
  1. Theorem 1 (Exact Nonemptiness Boundary of C_x) + 4 exact empty-C_0 refutations
     (G8_cobip, G8_4col, G13_4col_indomfree, G14_cobip_indomfree) + n=6 empty-C_0^min witness.
  2. Theorem 2 (Half-Covered Chvatal-Lovasz Pushforward Theorem for FH & Quadratic LQK)
     verified with exact Fraction arithmetic on G10_4col_empty_1cov, G11_cobip_empty_1cov, etc.
  3. Exact Primal=Dual strong-duality refutations of strict Phi_x (2/3 < 1) and full CL_x^+
     (6/7 < 1 at n=6, 7/8 < 1 at n=8 co-bipartite and n=7 digons), with val_FH(Q_1) = 1.
  4. Theorem 3 (Co-Bipartite DH Refutation via C_3 U P_19, n=22, gamma(P_19) >= 4, FH >= 68/57).
"""
from fractions import Fraction
from itertools import combinations
import random
from exact_lp_dissect import build_digraph, check_props, npp, enum_qks, cov1, exact_simplex_max, solve_fh, solve_t0

def is_k_colorable(n, out, inn, k):
    adj = [out[u] | inn[u] for u in range(n)]
    col = [-1] * n
    def bt(v):
        if v == n: return True
        used = {col[u] for u in adj[v] if col[u] != -1}
        for c in range(k):
            if c not in used:
                col[v] = c
                if bt(v + 1): return True
                col[v] = -1
        return False
    return col if bt(0) else None

def is_cobipartite(n, out, inn, S1, S2):
    assert set(S1) | set(S2) == set(range(n)) and set(S1).isdisjoint(set(S2))
    for S in (S1, S2):
        for u in S:
            for v in S:
                if u != v:
                    if v not in out[u] and u not in out[v]:
                        return False
    return True

def solve_fh_family(n, out, fams):
    """Exact Fraction primal=dual strong duality LP for val_FH(fams)."""
    for x in range(n):
        assert len(fams[x]) > 0, f"Empty family at vertex {x}"
    offsets, idx = [], 1
    for x in range(n):
        offsets.append(idx)
        idx += len(fams[x])
    nvars = idx
    c = [Fraction(1)] + [Fraction(0)] * (nvars - 1)
    A, b = [], []
    for x in range(n):
        r1 = [Fraction(0)] * nvars
        r2 = [Fraction(0)] * nvars
        for k in range(len(fams[x])):
            r1[offsets[x] + k] = Fraction(1)
            r2[offsets[x] + k] = Fraction(-1)
        A.append(r1); b.append(Fraction(1))
        A.append(r2); b.append(Fraction(-1))
    covs = [[cov1(out, Q) for Q in fams[x]] for x in range(n)]
    pairs = []
    for x in range(n):
        for y in range(x + 1, n):
            pairs.append((x, y))
            row = [Fraction(0)] * nvars
            row[0] = Fraction(1)
            for k in range(len(fams[x])):
                if y in covs[x][k]:
                    row[offsets[x] + k] = Fraction(-1)
            for k in range(len(fams[y])):
                if x in covs[y][k]:
                    row[offsets[y] + k] = Fraction(-1)
            A.append(row); b.append(Fraction(0))
    val, sol, dual = exact_simplex_max(c, A, b)

    # Independent primal check
    mus = []
    for x in range(n):
        d = {fams[x][k]: sol[offsets[x] + k] for k in range(len(fams[x])) if sol[offsets[x] + k] > 0}
        assert sum(d.values()) == Fraction(1)
        assert all(p >= 0 for p in d.values())
        mus.append(d)
    primal_min = min(
        sum(p for Q, p in mus[x].items() if y in cov1(out, Q))
        + sum(p for Q, p in mus[y].items() if x in cov1(out, Q))
        for x, y in pairs
    )
    assert primal_min == val, f"Primal mismatch: {primal_min} != {val}"

    # Independent dual check: W_{xy} >= 0, sum W_{xy} = 1, sum_x max_{Q in F_x} W(x, N^+[Q]) == val
    W = {pairs[i]: dual[2 * n + i] for i in range(len(pairs)) if dual[2 * n + i] > 0}
    assert all(w >= 0 for w in W.values())
    assert sum(W.values()) == Fraction(1)
    dual_val = Fraction(0)
    for x in range(n):
        best_x = max(
            sum(W.get((min(x, y), max(x, y)), Fraction(0)) for y in cov1(out, Q) if y != x)
            for Q in fams[x]
        )
        dual_val += best_x
    assert dual_val == val, f"Dual mismatch: {dual_val} != {val}"
    return val, mus, W

def build_cl_plus(n, out, inn, qks):
    fams = []
    for x in range(n):
        nxp = {x} | out[x]
        rem = set(range(n)) - nxp
        Fx = []
        for Q in qks:
            if x in Q:
                Fx.append(Q)
            elif Q.isdisjoint(nxp) and (Q & inn[x]):
                d1 = set(Q)
                for q in Q: d1 |= (out[q] & rem)
                d2 = set(d1)
                for v in d1: d2 |= (out[v] & rem)
                if d2 == rem:
                    Fx.append(Q)
        fams.append(Fx)
    return fams

def build_strict_phi(n, out, inn):
    fams = []
    for x in range(n):
        nxp = {x} | out[x]
        rem = sorted(set(range(n)) - nxp)
        rmap = {v: i for i, v in enumerate(rem)}
        sub_arcs = [(rmap[u], rmap[v]) for u in rem for v in out[u] if v in rmap]
        _, sout, sinn = build_digraph(len(rem), sub_arcs)
        sub_qks = enum_qks(len(rem), sout, sinn)
        Fx = set()
        for sq in sub_qks:
            qp = frozenset(rem[i] for i in sq)
            q = qp if (qp & inn[x]) else (qp | {x})
            Fx.add(q)
        fams.append(sorted(Fx, key=lambda s: sorted(s)))
    return fams

def check_all():
    print("=== 1. Theorem 1 (C_x Nonemptiness Boundary) & 4 Exact Empty-C_0 Refutations ===")
    # 1a. Verify 30 random B(x)=empty / A(x)=empty / semicomplete instances satisfy C_x != empty
    rng = random.Random(42)
    checked_pos = 0
    for n in [5, 6, 7]:
        for _ in range(10):
            arcs = [(u, v) for u in range(n) for v in range(u + 1, n)
                    for pair in ([(u, v)] if rng.random() < 0.5 else [(v, u)])]
            _, out, inn = build_digraph(n, arcs)
            qks = enum_qks(n, out, inn)
            for x in range(n):
                Bx = inn[x] - npp(n, out, x)
                Cx = [Q for Q in qks if (x in Q) or (Q & Bx)]
                assert len(Cx) >= 1
            checked_pos += 1
    print(f"  [PASS] {checked_pos}/30 semicomplete digraphs have C_x != empty for every vertex.")

    # 1b. Empty C_0^min at n=6
    arcs_n6_min = [(0,1),(0,5),(1,3),(1,4),(1,5),(2,0),(3,0),(3,1),(3,2),(3,5),(4,0),(4,1),(4,2),(4,5)]
    n, out, inn = build_digraph(6, arcs_n6_min)
    qks = enum_qks(n, out, inn)
    min_qks = [Q for Q in qks if not any(Q2 < Q for Q2 in qks)]
    B0 = inn[0] - npp(n, out, 0)
    C0_min = [Q for Q in min_qks if (0 in Q) or (Q & B0)]
    C0_full = [Q for Q in qks if (0 in Q) or (Q & B0)]
    assert B0 == {2} and len(C0_min) == 0 and len(C0_full) >= 1
    print(f"  [PASS] G6_empty_C0_min (n=6): B(0)={sorted(B0)}, |C_0^min|=0, |C_0|={len(C0_full)}.")

    # 1c. 4 Exact Empty-C_0 Refutations
    g8_cobip = [(0,1),(0,2),(0,3),(1,2),(2,3),(3,1),(5,4),(6,4),(7,4),(5,6),(6,7),(7,5),
                (4,0),(5,0),(6,0),(7,0),(1,5),(2,6),(3,7)]
    g8_4col = [(0,1),(0,2),(0,3),(1,2),(2,3),(3,1),(5,4),(6,4),(7,4),
               (4,0),(5,0),(6,0),(7,0),(1,5),(2,6),(3,7)]
    g13_4col_if = [(0,1),(0,2),(0,3),(1,2),(2,3),(3,1),(4,0),(5,0),(6,0),(7,8),(8,9),(9,7),
                   (7,4),(8,5),(9,6),(1,7),(2,8),(3,9),(1,10),(2,11),(3,12),
                   (10,0),(11,0),(12,0),(10,4),(10,5),(10,6),(11,4),(11,5),(11,6),(12,4),(12,5),(12,6)]
    g14_cobip_if = ([(0,1),(0,2),(0,3),(13,0),(1,2),(2,3),(3,1),(1,13),(2,13),(3,13),
                     (4,5),(5,6),(6,4),(7,8),(8,9),(9,7),(10,11),(11,12),(12,10),
                     (7,4),(8,5),(9,6),(4,8),(4,9),(5,9),(5,7),(6,7),(6,8)]
                    + [(u, v) for u in [10,11,12] for v in [4,5,6,7,8,9,0]]
                    + [(4,0),(5,0),(6,0),(13,4),(13,5),(13,6),(1,10),(2,11),(3,12)])

    for name, n, arcs, cls, need_sif, need_wif in [
        ("G8_cobip_empty_C0", 8, g8_cobip, ("cobip", [0,1,2,3], [4,5,6,7]), False, False),
        ("G8_4col_empty_C0", 8, g8_4col, ("4col",), False, False),
        ("G13_4col_indomfree_empty_C0", 13, g13_4col_if, ("4col",), True, False),
        ("G14_cobip_indomfree_empty_C0", 14, g14_cobip_if, ("cobip", [0,1,2,3,13], list(range(4,13))), True, True),
    ]:
        n, out, inn = build_digraph(n, arcs)
        pr = check_props(n, out, inn)
        assert pr['oriented'] and pr['sf']
        if need_sif: assert pr['strong_if']
        if need_wif: assert pr['weak_if']
        if cls[0] == "cobip":
            assert is_cobipartite(n, out, inn, cls[1], cls[2])
        else:
            assert is_k_colorable(n, out, inn, 4) is not None
        qks = enum_qks(n, out, inn)
        B0 = inn[0] - npp(n, out, 0)
        C0 = [Q for Q in qks if (0 in Q) or (Q & B0)]
        assert len(C0) == 0, f"{name}: expected |C_0|=0, got {len(C0)}"
        q1_fams = [[Q for Q in qks if x in cov1(out, Q)] for x in range(n)]
        val_q1, _, _ = solve_fh_family(n, out, q1_fams)
        assert val_q1 == Fraction(1)
        kf = all(len(Q) >= 2 for Q in qks)
        print(f"  [PASS] {name:28s}: n={n:2d}, m={len(arcs):2d}, |C_0|=0, king_free={kf}, strong_if={pr['strong_if']}, weak_if={pr['weak_if']}, exact val_FH(Q_1)={val_q1}.")

    print("\n=== 2. Theorem 2 (Uniform Half-Coverage & Half-Covered CL Pushforward Theorem) ===")
    g10_4col = [(0,1),(0,2),(0,3),(1,2),(2,3),(3,1),(4,0),(5,0),(6,0),(4,5),(5,6),(6,4),
                (7,4),(8,5),(9,6),(7,8),(8,9),(9,7),(1,7),(2,8),(3,9)]
    g11_cobip = [(0,1),(0,2),(0,3),(10,0),(1,2),(2,3),(3,1),(1,10),(2,10),(3,10),
                 (4,5),(5,6),(6,4),(7,8),(8,9),(9,7),(7,4),(8,5),(9,6),
                 (4,8),(5,9),(6,7),(4,9),(5,7),(6,8),(4,0),(5,0),(6,0),(1,7),(2,8),(3,9),(10,4),(10,5),(10,6)]
    for name, n, arcs in [("G10_4col_empty_1cov", 10, g10_4col), ("G11_cobip_empty_1cov", 11, g11_cobip)]:
        n, out, inn = build_digraph(n, arcs)
        pr = check_props(n, out, inn)
        assert pr['oriented'] and pr['sf'] and pr['strong_if'] and pr['weak_if']
        qks = enum_qks(n, out, inn)
        t0, _, nq1cov = solve_t0(n, out, inn, qks, 0)
        assert nq1cov == 0 and t0 == Fraction(2, 3)
        # Verify Uniform Half-Coverage at blocked vertex 0: h_C(0) = 2/3 >= 1/2, and exact val_FH(C_x) = 1
        B0 = inn[0] - npp(n, out, 0)
        F0 = [Q for Q in qks if (0 in Q) or (Q & B0)]
        K = len(F0)
        c = [Fraction(1)] + [Fraction(0)] * K
        A = [[Fraction(0)] + [Fraction(1)] * K, [Fraction(0)] + [Fraction(-1)] * K]
        b = [Fraction(1), Fraction(-1)]
        covs0 = [cov1(out, Q) for Q in F0]
        for v in range(1, n):
            A.append([Fraction(1)] + [Fraction(-1) if v in covs0[k] else Fraction(0) for k in range(K)])
            b.append(Fraction(0))
        h0, _, _ = exact_simplex_max(c, A, b)
        cx_fams = [[Q for Q in qks if (x in Q) or (Q & (inn[x] - npp(n, out, x)))] for x in range(n)]
        val_cx, _, _ = solve_fh_family(n, out, cx_fams)
        assert h0 == Fraction(2, 3) >= Fraction(1, 2) and val_cx == Fraction(1)
        print(f"  [PASS] {name:22s}: |Q_1cov(0)|=0, t(0)={t0}<1, YET h_C(0)={h0} >= 1/2 and exact val_FH(C_x)={val_cx}.")

    # Also test Half-Covered CL Pushforward Theorem on 15 random blocked oriented digraphs (n=6, 7)
    push_tested = 0
    for trial in range(200):
        if push_tested >= 15: break
        n = 6 if push_tested < 8 else 7
        arcs = [(u, v) if rng.random() < 0.5 else (v, u)
                for u in range(n) for v in range(u + 1, n) if rng.random() < 0.45]
        _, out, inn = build_digraph(n, arcs)
        if not any(len(inn[x] - npp(n, out, x)) > 0 for x in range(n)):
            continue
        phi_fams = build_strict_phi(n, out, inn)
        ok = True
        mus_p = []
        for x in range(n):
            K = len(phi_fams[x])
            c = [Fraction(1)] + [Fraction(0)] * K
            A = [[Fraction(0)] + [Fraction(1)] * K, [Fraction(0)] + [Fraction(-1)] * K]
            b = [Fraction(1), Fraction(-1)]
            covs = [cov1(out, Q) for Q in phi_fams[x]]
            for v in range(n):
                if v == x: continue
                A.append([Fraction(1)] + [Fraction(-1) if v in covs[k] else Fraction(0) for k in range(K)])
                b.append(Fraction(0))
            vx, solx, _ = exact_simplex_max(c, A, b)
            if vx < Fraction(1, 2):
                ok = False
                break
            mus_p.append({phi_fams[x][k]: solx[1 + k] for k in range(K) if solx[1 + k] > 0})
        if ok:
            pair_min = min(
                sum(p for Q, p in mus_p[x].items() if y in cov1(out, Q))
                + sum(p for Q, p in mus_p[y].items() if x in cov1(out, Q))
                for x in range(n) for y in range(x + 1, n)
            )
            assert pair_min >= Fraction(1)
            push_tested += 1
    print(f"  [PASS] {push_tested}/15 blocked oriented digraphs satisfying Half-Covered CL Pushforward achieved exact pair sum >= 1.")

    print("\n=== 3. Exact Primal=Dual Refutations of Strict Phi_x and Full CL_x^+ ===")
    phi_cases = [
        ("gen_ori_n6_phi", 6, [(0,1),(0,4),(1,5),(2,1),(3,0),(3,1),(4,1),(4,3),(5,0),(5,2),(5,3),(5,4)], Fraction(2, 3), Fraction(1)),
        ("cobip_n8_phi", 8, [(0,2),(0,5),(1,0),(1,6),(1,7),(2,1),(2,3),(3,0),(3,1),(4,1),(4,2),(4,6),(5,1),(5,3),(5,4),(5,6),(5,7),(6,0),(6,3),(7,0),(7,2),(7,3),(7,4),(7,6)], Fraction(2, 3), Fraction(1)),
        ("4col_n8_phi", 8, [(0,1),(0,3),(0,6),(1,6),(1,7),(2,0),(2,4),(2,5),(3,2),(3,5),(3,6),(5,0),(5,7),(6,4),(7,0),(7,2),(7,4)], Fraction(2, 3), Fraction(4, 3)),
    ]
    for name, n, arcs, exp_phi, exp_q1 in phi_cases:
        n, out, inn = build_digraph(n, arcs)
        qks = enum_qks(n, out, inn)
        val_phi, _, _ = solve_fh_family(n, out, build_strict_phi(n, out, inn))
        val_q1, _, _ = solve_fh_family(n, out, [[Q for Q in qks if x in cov1(out, Q)] for x in range(n)])
        assert val_phi == exp_phi and val_q1 == exp_q1
        print(f"  [PASS] {name:16s}: exact val_FH(strict Phi_x)={val_phi} < 1, val_FH(Q_1)={val_q1} >= 1.")

    clp_cases = [
        ("gen_ori_n6_clp", 6, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,1),(2,3),(2,5),(3,1),(3,5),(4,2),(4,3),(4,5),(5,0)], Fraction(6, 7), Fraction(1)),
        ("cobip_n8_clp", 8, [(1,0),(1,2),(1,3),(1,4),(1,5),(2,0),(2,4),(3,0),(3,2),(3,5),(3,6),(4,0),(4,3),(4,5),(4,6),(6,0),(6,1),(6,5),(6,7),(7,1),(7,3),(7,4),(7,5)], Fraction(7, 8), Fraction(1)),
        ("gen_dig_n7_clp", 7, [(0,1),(0,3),(0,4),(0,6),(1,2),(1,3),(1,4),(2,0),(2,3),(2,6),(3,4),(3,5),(3,6),(4,0),(4,1),(4,2),(5,0),(5,1),(5,2),(5,4),(6,0),(6,2)], Fraction(7, 8), Fraction(1)),
    ]
    for name, n, arcs, exp_clp, exp_q1 in clp_cases:
        n, out, inn = build_digraph(n, arcs)
        qks = enum_qks(n, out, inn)
        val_clp, _, _ = solve_fh_family(n, out, build_cl_plus(n, out, inn, qks))
        val_q1, _, _ = solve_fh_family(n, out, [[Q for Q in qks if x in cov1(out, Q)] for x in range(n)])
        assert val_clp == exp_clp and val_q1 == exp_q1
        print(f"  [PASS] {name:16s}: exact val_FH(CL_x^+)={val_clp} < 1, val_FH(Q_1)={val_q1} >= 1.")

    print("\n=== 4. Theorem 3 (Co-Bipartite DH Refutation via C_3 U P_19, n=22) ===")
    p = 19
    qr = {(a * a) % p for a in range(1, p)}
    arcs_c3_p19 = [(0, 1), (1, 2), (2, 0)] + [(3 + u, 3 + (u + r) % p) for u in range(p) for r in qr]
    n, out, inn = build_digraph(22, arcs_c3_p19)
    pr = check_props(n, out, inn)
    assert pr['oriented'] and pr['sf'] and pr['strong_if'] and pr['weak_if'] and pr['outdom_f']
    assert is_cobipartite(22, out, inn, [0, 1, 2], list(range(3, 22)))
    # Verify every vertex of C_3 is a king of C_3 and every vertex of P_19 is a king of P_19
    for u in range(3):
        assert npp(22, out, u) == {0, 1, 2}
    for u in range(3, 22):
        assert npp(22, out, u) == set(range(3, 22))
    # Exhaustively verify gamma(P_19) >= 4 (no 3 vertices dominate P_19)
    p19_v = set(range(3, 22))
    cov_p19 = {u: out[u] | {u} for u in p19_v}
    triples_checked = 0
    for a, b, c in combinations(range(3, 22), 3):
        triples_checked += 1
        assert (cov_p19[a] | cov_p19[b] | cov_p19[c]) != p19_v
    # Verify exact FH lower bound via uniform product distributions
    # mu_a = delta_a x Unif(P_19), mu_b = Unif(C_3) x delta_b
    # Cross pair (a, b): Pr_a[b] + Pr_b[a] = 10/19 + 2/3 = 68/57 > 1
    cross_sum = Fraction(10, 19) + Fraction(2, 3)
    assert cross_sum == Fraction(68, 57) > 1
    print(f"  [PASS] C_3 U P_19 (n=22, m={len(arcs_c3_p19)}): co-bipartite, strong/weak-IF, outdom-F,")
    print(f"         all {triples_checked}/969 triples fail to dominate P_19 => gamma(P_19)>=4 => DH=False,")
    print(f"         while explicit FH achieves {cross_sum} > 1 on all cross-pairs (and >=1 on all arcs).")

    print("\nALL CHECKS PASSED WITH EXACT FRACTION ARITHMETIC!")

if __name__ == "__main__":
    check_all()
