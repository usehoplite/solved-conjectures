#!/usr/bin/env python3
"""Exact integer/Fraction verification for Lane 110 (scratch/sqk-lane-delta4-oriented-close/)."""

from fractions import Fraction
from itertools import product


def eval_digraph_exact(n, arcs, oriented=True):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        if oriented:
            assert u not in out[v], f"Digon found: {u} <-> {v}"
        out[u].add(v)
        inn[v].add(u)
    assert all(len(out[v]) >= 1 for v in range(n)), "Not sink-free"
    assert all(len(inn[v]) >= 1 for v in range(n)), "Not source-free"

    S = [set() for _ in range(n)]
    T = [set() for _ in range(n)]
    U = [set() for _ in range(n)]
    a1 = [1] * n
    m1 = [0] * n
    delta = [0] * n
    A = [set() for _ in range(n)]
    Tinv = [set() for _ in range(n)]

    for v in range(n):
        Npv = out[v]
        Npv_c = Npv | {v}
        for s in range(n):
            if s not in Npv_c and inn[s].issubset(Npv):
                S[v].add(s)
        NpS = set()
        for s in S[v]:
            NpS |= out[s]
        T[v] = NpS - (Npv_c | S[v])
        U[v] = Npv_c | S[v] | T[v]
        a1[v] = 0 if (S[v] & inn[v]) else 1
        m1[v] = len(Npv) + len(T[v]) - len(S[v]) - 1 + 2 * (1 - a1[v])
        delta[v] = len(S[v]) - len(Npv)
        for s in S[v]:
            A[s].add(v)
        for t in T[v]:
            Tinv[t].add(v)

    # t=2 directed arc margins
    t2_arc = {}
    lh_pen = [0] * n
    max_lh = -999
    for u in range(n):
        for v in out[u]:
            base = {u, v} | out[u] | out[v]
            Np = out[u] | out[v]
            Suv = {s for s in range(n) if s not in base and inn[s].issubset(Np)}
            NpS = set()
            for s in Suv:
                NpS |= out[s]
            Uuv = base | Suv | NpS
            a_arc = 0 if ((Suv & inn[u]) and (Suv & inn[v])) else 1
            m = len(Uuv) - 2 * (len(Suv) + a_arc)
            t2_arc[(u, v)] = m
            if len(out[u]) == 1:
                max_lh = max(max_lh, m)
                if a1[v] == 1 and u not in U[v]:
                    lh_pen[v] = 1

    # Exact Fraction discharging: Phi_0, Phi_loc^*, Phi_13, Phi_123
    phi0 = [Fraction(0)] * n
    for v in range(n):
        phi0[v] = (
            sum(Fraction(len(A[u]), len(out[u])) for u in inn[v])
            - len(inn[v])
            - len(Tinv[v])
            - 2 * (1 - a1[v])
            - lh_pen[v]
        )
    lhs = sum(
        len(S[w]) - len(out[w]) - len(T[w]) - 2 * (1 - a1[w]) - lh_pen[w]
        for w in range(n)
    )
    assert sum(phi0) == lhs, f"Phi_0 conservation failed: {sum(phi0)} != {lhs}"

    phi_star_net = list(phi0)
    for u in range(n):
        if len(out[u]) == 1 and len(inn[u]) == 1:
            v = next(iter(out[u]))
            phi_star_net[u] += 1
            phi_star_net[v] -= 1
    assert sum(phi_star_net) == lhs

    p13 = list(phi0)
    for u in range(n):
        if len(out[u]) == 1 and phi0[u] < 0:
            v = next(iter(out[u]))
            p13[v] += phi0[u]
            p13[u] -= phi0[u]
        elif len(out[u]) >= 2 and len(inn[u]) == 1 and phi0[u] < 0:
            p = next(iter(inn[u]))
            p13[p] += phi0[u]
            p13[u] -= phi0[u]
    assert sum(p13) == lhs

    p123 = list(p13)
    for p in range(n):
        if p13[p] >= 0:
            continue
        targets = [next(iter(out[u])) for u in out[p] if len(out[u]) == 1]
        if targets:
            share = p13[p] / len(targets)
            p123[p] -= p13[p]
            for v in targets:
                p123[v] += share
    assert sum(p123) == lhs

    return {
        "out": out,
        "inn": inn,
        "S": S,
        "T": T,
        "a1": a1,
        "m1": m1,
        "delta": delta,
        "t2_arc": t2_arc,
        "max_lh": max_lh,
        "phi_star_net": phi_star_net,
        "p13": p13,
        "p123": p123,
        "sum": lhs,
    }


def suite1_target1_theorems():
    print("=== Suite 1: Target 1 (Delta^*=0, Oriented 2<=d+<=4 t=1, Oriented Delta^+<=4 t<=2) ===")

    # 1A. Exhaustive verification of Theorem 2's Delta^*=0 oriented bipartite elimination
    # for d = d^+(v^*) in {2, 3, 4}: 0 valid oriented bipartite configs with d^+(s)>=2, d^-(s)>=1.
    for d in [2, 3, 4]:
        valid = 0
        # For each s in 0..d-1: N^-(s) is nonempty subset of X={0..d-1},
        # N^+(s) is subset of X \ N^-(s) of size >= 2.
        opts = []
        for in_m in range(1, 1 << d):
            rem = ((1 << d) - 1) & ~in_m
            for out_m in range(1, 1 << d):
                if (out_m & ~rem) == 0 and bin(out_m).count("1") >= 2:
                    opts.append((in_m, out_m))
        if d <= 3:
            for cfg in product(opts, repeat=d):
                ok = True
                for s in range(d):
                    ns = cfg[s][1]
                    dp = bin(ns).count("1")
                    Ss = [s2 for s2 in range(d) if s2 != s and (cfg[s2][0] & ~ns) == 0]
                    Ts_m = 0
                    for s2 in Ss:
                        Ts_m |= cfg[s2][1]
                    Ts_m &= ~ns
                    if len(Ss) < dp + bin(Ts_m).count("1"):
                        ok = False
                        break
                if ok:
                    valid += 1
        else:
            # For d = 4, check all 4-tuples of opts (|opts| = 4*(3+1) + 6*1 = 22, 22^4 = 234,256)
            assert len(opts) == 22
            for cfg in product(opts, repeat=4):
                ok = True
                for s in range(4):
                    ns = cfg[s][1]
                    dp = bin(ns).count("1")
                    Ss = [s2 for s2 in range(4) if s2 != s and (cfg[s2][0] & ~ns) == 0]
                    if len(Ss) < dp:
                        ok = False
                        break
                    Ts_m = 0
                    for s2 in Ss:
                        Ts_m |= cfg[s2][1]
                    Ts_m &= ~ns
                    if len(Ss) < dp + bin(Ts_m).count("1"):
                        ok = False
                        break
                if ok:
                    valid += 1
        assert valid == 0, f"Unexpected valid oriented Delta*=0 config at d={d}"
        print(f"  [PASS] Oriented Delta^*=0 exhaustive check d={d}: 0 valid configs (confirms Theorem 2)")

    # 1B. Witness C_3[I_3] + 1 partner leaf per hub (oriented, 2 <= d+ <= 4, tight max_t1 = 0)
    k = 3
    n_ck = 6 * k  # 3 hubs + 3 leaves per block
    arcs_ck = set()
    for i in range(k):
        for a in range(3):
            h = 3 * i + a
            for b in range(3):
                arcs_ck.add((h, 3 * ((i + 1) % k) + b))
            l = 3 * k + 3 * i + a
            arcs_ck.add((h, l))
            # leaf l has d^+(l) = 2: points to the 2 OTHER hubs in block i
            for b in range(3):
                if b != a:
                    arcs_ck.add((l, 3 * i + b))
    r_ck = eval_digraph_exact(n_ck, arcs_ck, oriented=True)
    assert all(2 <= len(r_ck["out"][v]) <= 4 for v in range(n_ck))
    assert max(r_ck["m1"]) == 0, f"Expected tight max_t1=0, got {max(r_ck['m1'])}"
    print(f"  [PASS] Tight witness C_3[I_3]+1lf (n={n_ck}, oriented 2<=d+<=4): max_t1 = 0")

    # 1C. Witness G_18^{ori} (oriented, 1 <= d+ <= 4): fails t=1, Delta*=0, Delta(x1)=0, lh-arc passes at 0
    n18 = 18
    arcs18 = set()
    for i in range(3):
        for a in range(2):
            h = 2 * i + a
            arcs18.add((h, 2 * ((i + 1) % 3) + 0))
            arcs18.add((h, 2 * ((i + 1) % 3) + 1))
            for b in range(2):
                l = 6 + 4 * i + 2 * a + b
                arcs18.add((h, l))
                arcs18.add((l, 2 * i + (1 - a)))
    r18 = eval_digraph_exact(n18, arcs18, oriented=True)
    assert max(r18["m1"]) == -1
    assert min(r18["delta"]) == 0
    # Verify Theorem 3's exact leaf-hub arc (s0 -> x1) inside N^+[v*] U S(v*) achieves >= 0
    vstar = next(v for v in range(n18) if r18["delta"][v] == 0)
    s0 = next(s for s in r18["S"][vstar] if len(r18["out"][s]) == 1)
    x1 = next(iter(r18["out"][s0]))
    assert r18["delta"][x1] == 0
    assert r18["t2_arc"][(s0, x1)] >= 0
    print(f"  [PASS] Witness G_18^{{ori}} (n=18, oriented 1<=d+<=4): max_t1=-1, Delta*=0, Delta(x1)=0, margin_2arc(s0->x1)={r18['t2_arc'][(s0, x1)]}")

    # 1D. Witness G_18^{dig,2} (digons, 2 <= d+ <= 4): fails t=1, Delta*=0, Delta(x1)=0, local t2_arc = +1
    arcs18d = set()
    for i in range(3):
        for a in range(2):
            h = 2 * i + a
            arcs18d.add((h, 2 * ((i + 1) % 3) + 0))
            arcs18d.add((h, 2 * ((i + 1) % 3) + 1))
            for b in range(2):
                l = 6 + 4 * i + 2 * a + b
                arcs18d.add((h, l))
                arcs18d.add((l, 2 * i + 0))
                arcs18d.add((l, 2 * i + 1))
    r18d = eval_digraph_exact(n18, arcs18d, oriented=False)
    assert all(2 <= len(r18d["out"][v]) <= 4 for v in range(n18))
    assert max(r18d["m1"]) == -1
    assert min(r18d["delta"]) == 0
    assert max(r18d["t2_arc"].values()) == 1
    print("  [PASS] Witness G_18^{dig,2} (n=18, digons 2<=d+<=4): max_t1=-1, Delta*=0, max_t2_arc=+1")


def suite2_target2_discharging():
    print("\n=== Suite 2: Target 2 (Oriented Delta^-<=4 q>=2 Structural Bounds & 2-Hop Discharging) ===")

    # 2A. Exact Fraction check: k=2, q=2 (a1=1) => max Phi_loc*(v) = 0, net <= -1
    best_k2q2 = max(2 * (min(4, t) - 2) - t for t in range(5))
    assert best_k2q2 == 0 and best_k2q2 - 1 == -1
    print(f"  [PASS] k=2, q=2 (a1=1): max Phi_loc*(v) = {best_k2q2}, after -1 lh-arc = {best_k2q2 - 1} <= 0")

    # 2B. Exact Fraction check: k=4, q=2 (a1=1) with (4a)-(4c) for t=0..4
    expected_k4q2 = {
        0: Fraction(-4, 3),
        1: Fraction(1, 3),
        2: Fraction(13, 6),
        3: Fraction(3, 1),
        4: Fraction(2, 1),
    }
    for t in range(5):
        best = Fraction(-100)
        for in_u1 in range(4):
            for in_u2 in range(4):
                for w1_in_Aw2 in [0, 1]:
                    for w2_in_Aw1 in [0, 1]:
                        d1 = 3 if (w1_in_Aw2 and (in_u1 == 3 or in_u2 == 3)) else 2
                        d2 = 3 if (w2_in_Aw1 and (in_u1 == 3 or in_u2 == 3)) else 2
                        au1 = min(4, bin(in_u1).count("1") + t)
                        au2 = min(4, bin(in_u2).count("1") + t)
                        aw1 = min(4, w2_in_Aw1 + t)
                        aw2 = min(4, w1_in_Aw2 + t)
                        val = (au1 - 2) + (au2 - 2) + (Fraction(aw1, d1) - 1) + (Fraction(aw2, d2) - 1) - t
                        if val > best:
                            best = val
        assert best == expected_k4q2[t], f"t={t}: got {best}, expected {expected_k4q2[t]}"
    assert expected_k4q2[0] - 1 < 0 and expected_k4q2[1] - 1 < 0
    print("  [PASS] k=4, q=2 (a1=1) exact Fraction bounds verified: t=0 (-7/3), t=1 (-2/3), t=2 (+7/6), t=3 (+2), t=4 (+1)")

    # 2C. Exact conservation and values of Phi_123 on 4 benchmark witnesses:
    # (i) C_3[I_2]+2partner (n=18)
    arcs_c3 = set()
    for i in range(3):
        for a in range(2):
            h = 2 * i + a
            arcs_c3.add((h, 2 * ((i + 1) % 3) + 0))
            arcs_c3.add((h, 2 * ((i + 1) % 3) + 1))
            for b in range(2):
                l = 6 + 4 * i + 2 * a + b
                arcs_c3.add((h, l))
                arcs_c3.add((l, 2 * i + (1 - a)))
    r_c3 = eval_digraph_exact(18, arcs_c3, oriented=True)
    assert max(r_c3["m1"]) == -1 and r_c3["max_lh"] == 0 and max(r_c3["p123"]) == 0 and r_c3["sum"] == -6
    print("  [PASS] C_3[I_2]+2partner (n=18): max_t1=-1, max_lh=0, max_p123=0, sum=-6")

    # (ii) q=4 15-vertex cycle
    arcs_15 = set()
    for i in range(3):
        for j in range(4):
            u = 3 + 4 * i + j
            arcs_15.add((i, u))
            arcs_15.add((u, (i + 1) % 3))
    r_15 = eval_digraph_exact(15, arcs_15, oriented=True)
    assert max(r_15["p13"]) == 0 and max(r_15["p123"]) == 0 and r_15["sum"] == 0
    print("  [PASS] q=4 15v cycle (n=15): max_p13=0, max_p123=0, sum=0")

    # (iii) Layered q=2 gadget (n=30): phi_star_net = +1 -> phi_123 = 0
    C = 3
    arcs_30 = set()
    def vid(i, r): return 10 * (i % C) + r
    for i in range(C):
        v, p = vid(i, 0), vid(i, 1)
        u1, u2, w1, w2 = vid(i, 2), vid(i, 3), vid(i, 4), vid(i, 5)
        m1, m2, s1, s2 = vid(i, 6), vid(i, 7), vid(i, 8), vid(i, 9)
        vp, pp = vid(i - 1, 0), vid(i - 1, 1)
        arcs_30 |= {(p, u1), (p, u2), (u1, v), (u2, v), (w1, v), (w1, p), (w2, v), (w2, p), (vp, p), (pp, p)}
        for x in (vp, pp):
            for m in (m1, m2):
                arcs_30.add((x, m))
        for m in (m1, m2):
            for w in (w1, w2):
                arcs_30.add((m, w))
        arcs_30 |= {(v, s1), (v, s2), (s1, vid(i + 1, 6)), (s2, vid(i + 1, 7))}
    r_30 = eval_digraph_exact(30, arcs_30, oriented=True)
    assert max(r_30["phi_star_net"]) == 1 and max(r_30["p123"]) == 0 and r_30["sum"] == -45
    print("  [PASS] Layered q=2 gadget (n=30): max phi_star_net=+1 -> max phi_123=0, sum=-45")

    # (iv) Sharp unconstrained obstruction: C_3[I_2]+2p + q=4 extra hub (n=36)
    arcs_36 = set(arcs_c3)
    for i in range(3):
        vnode = 30 + i
        znode = 33 + i
        for b in range(4):
            xl = 18 + 4 * i + b
            arcs_36.add((2 * i, xl))
            arcs_36.add((xl, vnode))
        arcs_36.add((vnode, znode))
        arcs_36.add((znode, 33 + ((i + 1) % 3)))
    r_36 = eval_digraph_exact(36, arcs_36, oriented=True)
    assert max(r_36["m1"]) == 0 and max(r_36["p13"]) == 3 and max(r_36["p123"]) == Fraction(7, 3) and r_36["sum"] == -6
    print("  [PASS] Sharp unconstrained obstruction (n=36): max_t1=0, max_p13=+3, max_p123=+7/3, sum=-6")


if __name__ == "__main__":
    suite1_target1_theorems()
    suite2_target2_discharging()
    print("\nALL SUITES PASSED (exit code 0).")
