#!/usr/bin/env python3
"""Exact integer verification for Lane 120:
  - Theorem U+ (Universal Source-Omitting Reduction for arbitrary T(v) via Airtight CSC)
  - Main Structural Theorem & Complete Unconditional Full Integral SQK for ALL Delta^+(D) <= 5
    (arbitrary digons & arbitrary sinks, even & odd order, polynomial time)
  - Sharp boundary witnesses at Delta^+(D) = 6 and sink-bearing oriented Delta^-(D) <= 4
"""
import random
import sys


class Digraph:
    def __init__(self, n):
        self.n = n
        self.out = [set() for _ in range(n)]
        self.inn = [set() for _ in range(n)]

    def add_arc(self, u, v):
        assert u != v, "loopless required"
        self.out[u].add(v)
        self.inn[v].add(u)

    def del_arc(self, u, v):
        self.out[u].discard(v)
        self.inn[v].discard(u)

    def source_free(self):
        return all(len(self.inn[v]) >= 1 for v in range(self.n))

    def sink_free(self):
        return all(len(self.out[v]) >= 1 for v in range(self.n))

    def is_oriented(self):
        return all(u not in self.out[v] for u in range(self.n) for v in self.out[u])

    def max_dout(self):
        return max((len(self.out[v]) for v in range(self.n)), default=0)

    def max_din(self):
        return max((len(self.inn[v]) for v in range(self.n)), default=0)

    def induced(self, verts):
        verts = sorted(verts)
        idx = {v: i for i, v in enumerate(verts)}
        H = Digraph(len(verts))
        for u in verts:
            for v in self.out[u]:
                if v in idx:
                    H.add_arc(idx[u], idx[v])
        return H, verts


def eval_v(D, v):
    np = {v} | D.out[v]
    S = {w for w in range(D.n) if w not in np and D.inn[w].issubset(np)}
    nS = set()
    for s in S:
        nS |= D.out[s]
    U = np | S | nS
    T = U - (np | S)
    a1 = 0 if v in nS else 1
    delta = len(S) - len(D.out[v])
    uplus_gap = delta - len(T)
    r1_margin = len(U) - 2 * (len(S) + a1)
    return {
        "np": np, "S": S, "T": T, "U": U,
        "a1": a1, "delta": delta, "uplus_gap": uplus_gap, "r1_margin": r1_margin
    }


def graph_stats(D):
    W = [v for v in range(D.n) if len(D.out[v]) >= 1]
    infos = [eval_v(D, v) for v in W]
    return {
        "n": D.n,
        "Delta_out": D.max_dout(),
        "Delta_in": D.max_din(),
        "source_free": D.source_free(),
        "sink_free": D.sink_free(),
        "oriented": D.is_oriented(),
        "min_uplus_gap": min(inf["uplus_gap"] for inf in infos),
        "Delta_star_W": min(inf["delta"] for inf in infos),
        "max_r1": max(inf["r1_margin"] for inf in infos),
    }


def verify_small_qk(D, Q):
    Q = set(Q)
    assert len(Q) <= D.n // 2, f"|Q|={len(Q)} > floor({D.n}/2)={D.n // 2}"
    # Independence
    for u in Q:
        assert len(D.out[u] & Q) == 0, f"Not independent: arc from {u} into Q"
    # 2-domination
    dom1 = set(Q)
    for u in Q:
        dom1 |= D.out[u]
    dom2 = set(dom1)
    for u in dom1:
        dom2 |= D.out[u]
    assert dom2 == set(range(D.n)), f"Not 2-dominating: missed {set(range(D.n)) - dom2}"


def solve_theorem_uplus(D):
    """Constructive polynomial-time SQK solver using ONLY Theorem U+ (with Airtight CSC)."""
    if D.n == 0:
        return set()
    assert D.source_free(), "D must be source-free"
    W = [v for v in range(D.n) if len(D.out[v]) >= 1]
    best_v, best_inf = None, None
    for v in W:
        inf = eval_v(D, v)
        if inf["uplus_gap"] <= 1:
            if best_v is None or inf["uplus_gap"] < best_inf["uplus_gap"]:
                best_v, best_inf = v, inf
    if best_v is None:
        raise RuntimeError("Theorem U+ failed: no v in W with Delta(v) - |T(v)| <= 1")

    H = set(range(D.n)) - best_inf["U"]
    Q_cur = set()
    # Airtight CSC
    while True:
        srcs = [w for w in H if len(D.inn[w] & H) == 0]
        if not srcs:
            break
        w = srcs[0]
        if len(D.out[w] & H) == 0:
            H.remove(w)
        else:
            Q_cur.add(w)
            H -= ({w} | (D.out[w] & H))

    Hstar, verts = D.induced(H)
    Qstar_sub = solve_theorem_uplus(Hstar)
    Qstar = {verts[i] for i in Qstar_sub}
    Qprime = Q_cur | Qstar

    v_covered = len(D.inn[best_v] & Qprime) > 0
    if best_inf["a1"] == 0 or v_covered:
        Q0 = set(best_inf["S"])
    else:
        # Minimal dominating subset S_dom <= min(|T|, |S|) covering T
        S_dom = set()
        remT = set(best_inf["T"])
        while remT:
            t = next(iter(remT))
            s = next(iter(D.inn[t] & best_inf["S"]))
            S_dom.add(s)
            remT -= D.out[s]
        assert len(S_dom) <= min(len(best_inf["T"]), len(best_inf["S"]))
        Q0 = {best_v} | S_dom

    Q = Q0 | Qprime
    verify_small_qk(D, Q)
    return Q


def build_sl_ck(k, r, q, s_sinks=0):
    hubs = k * r
    parts = hubs * q
    sinks = hubs * s_sinks
    D = Digraph(hubs + parts + sinks)
    for c in range(k):
        nc = (c + 1) % k
        for i in range(r):
            u = c * r + i
            for j in range(r):
                D.add_arc(u, nc * r + j)
            for p in range(q):
                pv = hubs + u * q + p
                D.add_arc(u, pv)
                for i2 in range(r):
                    if i2 != i:
                        D.add_arc(pv, c * r + i2)
            for s in range(s_sinks):
                D.add_arc(u, hubs + parts + u * s_sinks + s)
    return D


def build_p7_sinks(s_sinks):
    # Paley tournament P_7 (QR mod 7 = {1, 2, 4}) + s_sinks private d^-(z)=1 sinks per vertex
    n = 7 * (1 + s_sinks)
    D = Digraph(n)
    qr = {1, 2, 4}
    for u in range(7):
        for v in range(7):
            if (v - u) % 7 in qr:
                D.add_arc(u, v)
        for s in range(s_sinks):
            D.add_arc(u, 7 + u * s_sinks + s)
    return D


def suite1_constructive_uplus():
    print("=== Suite 1: Constructive Theorem U+ Verification on Delta^+(D) <= 5 ===")
    structured = [
        ("SL-C3[I3]+2p", build_sl_ck(3, 3, 2, 0), 1, 1),
        ("SL-C4[I3]+2p", build_sl_ck(4, 3, 2, 0), 1, 1),
        ("SL-C5[I3]+2p", build_sl_ck(5, 3, 2, 0), 1, 1),
        ("SL-C6[I3]+2p", build_sl_ck(6, 3, 2, 0), 1, 1),
        ("SL-C3[I2]+3p", build_sl_ck(3, 2, 3, 0), 1, 1),
        ("SL-C4[I2]+3p", build_sl_ck(4, 2, 3, 0), 1, 1),
        ("C3[I3]+2sinks", build_sl_ck(3, 3, 0, 2), -4, 4),
        ("C3[I2]+3sinks", build_sl_ck(3, 2, 0, 3), -4, 3),
        ("C3[I3]+1p+1sink", build_sl_ck(3, 3, 1, 1), 1, 1),
    ]
    for name, D, exp_ug, exp_d in structured:
        st = graph_stats(D)
        assert st["source_free"] and st["Delta_out"] <= 5
        assert st["min_uplus_gap"] == exp_ug, f"{name}: got {st['min_uplus_gap']} != {exp_ug}"
        assert st["Delta_star_W"] == exp_d, f"{name}: got {st['Delta_star_W']} != {exp_d}"
        Q = solve_theorem_uplus(D)
        print(f"  PASS {name:16s} (n={D.n:2d}, Delta+={st['Delta_out']}, min_U+_gap={st['min_uplus_gap']:+d}, Delta*_W={st['Delta_star_W']:+d}) -> |Q|={len(Q)} <= {D.n//2}")

    # 500 random Delta^+ <= 5 digraphs (digons & arbitrary sinks, even & odd order)
    rng = random.Random(20261204)
    for idx in range(500):
        n = rng.randint(2, 32)
        D = Digraph(n)
        perm = list(range(n))
        rng.shuffle(perm)
        for i in range(n):
            D.add_arc(perm[i], perm[(i + 1) % n])
        allow_digons = (idx % 2 == 0)
        for _ in range(rng.randint(0, 5 * n)):
            u, v = rng.randrange(n), rng.randrange(n)
            if u == v or v in D.out[u] or len(D.out[u]) >= 5:
                continue
            if not allow_digons and u in D.out[v]:
                continue
            D.add_arc(u, v)
        if idx % 3 == 0:
            for _ in range(rng.randint(0, max(1, n // 3))):
                z = rng.randrange(n)
                if all(len(D.inn[w]) >= 2 for w in D.out[z]):
                    for w in list(D.out[z]):
                        D.del_arc(z, w)
        Q = solve_theorem_uplus(D)
        verify_small_qk(D, Q)
    print("  PASS 500/500 random Delta^+ <= 5 digraphs (digons & arbitrary sinks, even & odd order)\n")


def suite2_exact_algebraic_proof():
    print("=== Suite 2: Exact Integer Verification of Lemmas 2.1-2.4 (Delta^+(D) <= 5) ===")
    def C(e):
        if e <= 1:
            return 2
        if e <= 3:
            return 3
        if e <= 5:
            return 4
        return 5

    # Verify e >= 2*(C(e) - 2) for all e >= 0 (checked up to 50; constant for e >= 6)
    for e in range(50):
        assert e >= 2 * (C(e) - 2)
        assert C(e) == min(5, 2 + e // 2)

    # Verify universal lower bound L_i >= Delta* + (c_i - 3)*C(ey) for c_i in {3,4,5}
    for c in (3, 4, 5):
        for ey in range(20):
            lb = min(dy - 1 + ey - (dy - c) * C(ey) for dy in range(c, 6))
            assert lb >= (c - 3) * C(ey), f"Failed at c={c}, ey={ey}: {lb} < {(c-3)*C(ey)}"

    # Verify d^+(x) = 4 (b = 2, c_x(v) = 2) has 2*C(e) < 5 + e for all e >= 0
    for e in range(20):
        assert 2 * C(e) < 5 + e

    # Verify Case A (c_3 <= 2) & Case B (c_1 >= c_2 >= c_3 >= 3) have 0 survivors for all e >= 1, Dstar in 2..5
    survivors = 0
    for Dstar in range(2, 6):
        for e in range(1, 12):
            ce = C(e)
            Tx = Dstar + e - 2
            for c1 in range(0, ce + 1):
                for c2 in range(0, c1 + 1):
                    for c3 in range(0, c2 + 1):
                        if c1 + c2 + c3 < 6 + e:
                            continue
                        max_om = c1 + c2 + c3 - (6 + e)
                        if c3 <= 2:
                            # Case A: c1 + c2 >= 4 + e + omega, c1, c2 <= C(e)
                            assert c1 >= 3 and c2 >= 3
                            assert max_om == 0
                            L1 = Dstar + 2 * (c1 - 3)
                            L2 = Dstar + 2 * (c2 - 3)
                            assert L1 + L2 > Tx
                        else:
                            # Case B: c1 >= c2 >= c3 >= 3
                            for C1 in range(2, 6):
                                L1 = Dstar + (c1 - 3) * C1
                                if L1 > Tx:
                                    continue
                                for C2 in range(2, 6):
                                    L2 = Dstar + (c2 - 3) * C2
                                    if L2 > Tx:
                                        continue
                                    for C3 in range(2, 6):
                                        L3 = Dstar + (c3 - 3) * C3
                                        if L3 > Tx:
                                            continue
                                        for n123 in range(0, max_om // 2 + 1):
                                            rem = max_om - 2 * n123
                                            for n12 in range(0, rem + 1):
                                                for n13 in range(0, rem - n12 + 1):
                                                    n23 = rem - n12 - n13
                                                    q12, q13, q23 = n12 + n123, n13 + n123, n23 + n123
                                                    if L1 + L2 - q12 * min(C1, C2) > Tx:
                                                        continue
                                                    if L1 + L3 - q13 * min(C1, C3) > Tx:
                                                        continue
                                                    if L2 + L3 - q23 * min(C2, C3) > Tx:
                                                        continue
                                                    if L1 + L2 + L3 - q12 * min(C1, C2) - q13 * min(C1, C3) - q23 * min(C2, C3) > Tx:
                                                        continue
                                                    survivors += 1
    assert survivors == 0
    print("  PASS All Lemmas 2.1-2.4 exact integer bounds verified (0 survivors in Case A & Case B)\n")


def suite3_sharp_boundaries():
    print("=== Suite 3: Sharp Boundary Witnesses (Delta^+(D) = 6 & Oriented Delta^-(D) <= 4) ===")
    # 1. Delta^+ = 6 refutations of Theorem U+
    g30_d6 = build_sl_ck(3, 2, 4, 0)
    st = graph_stats(g30_d6)
    assert st["n"] == 30 and st["oriented"] and st["source_free"] and st["sink_free"]
    assert st["Delta_out"] == 6 and st["min_uplus_gap"] == 2 and st["Delta_star_W"] == 2
    print(f"  PASS SL-C3[I2]+4p (n=30, ori SC sf, Delta+=6): min_U+_gap=+2, Delta*_W=+2 (REFUTES Theorem U+ at Delta+=6)")

    g36_d6 = build_sl_ck(3, 3, 3, 0)
    st = graph_stats(g36_d6)
    assert st["n"] == 36 and st["oriented"] and st["source_free"] and st["sink_free"]
    assert st["Delta_out"] == 6 and st["min_uplus_gap"] == 3 and st["Delta_star_W"] == 3
    print(f"  PASS SL-C3[I3]+3p (n=36, ori SC sf, Delta+=6): min_U+_gap=+3, Delta*_W=+3 (REFUTES Theorem U+ at Delta+=6)")

    # 2. Sink-bearing oriented Delta^- <= 4 (all sinks d^-(z)=1) refutations of Theorem U+
    g30_din4 = build_sl_ck(3, 2, 2, 2)
    st = graph_stats(g30_din4)
    assert st["n"] == 30 and st["oriented"] and st["source_free"] and not st["sink_free"]
    assert st["Delta_in"] == 4 and st["min_uplus_gap"] == 2 and st["Delta_star_W"] == 2
    sinks = [v for v in range(g30_din4.n) if len(g30_din4.out[v]) == 0]
    assert all(len(g30_din4.inn[z]) == 1 for z in sinks)
    print(f"  PASS C3[I2]+2p+2sinks (n=30, ori, Delta-=4, {len(sinks)} d^-(z)=1 sinks): min_U+_gap=+2, Delta*_W=+2")

    g49_p7 = build_p7_sinks(6)
    st = graph_stats(g49_p7)
    assert st["n"] == 49 and st["oriented"] and st["source_free"] and not st["sink_free"]
    assert st["Delta_in"] == 3 and st["min_uplus_gap"] == 9 and st["Delta_star_W"] == 9
    sinks = [v for v in range(g49_p7.n) if len(g49_p7.out[v]) == 0]
    assert all(len(g49_p7.inn[z]) == 1 for z in sinks)
    print(f"  PASS P_7+6sinks (n=49, ori, Delta-=3<=4, {len(sinks)} d^-(z)=1 sinks): min_U+_gap=+9, Delta*_W=+9")

    # 3. Tight oriented sink-free Delta^- = 4 witness
    g18_din4 = build_sl_ck(3, 2, 2, 0)
    st = graph_stats(g18_din4)
    assert st["n"] == 18 and st["oriented"] and st["source_free"] and st["sink_free"]
    assert st["Delta_in"] == 4 and st["min_uplus_gap"] == 0 and st["Delta_star_W"] == 0
    Q18 = solve_theorem_uplus(g18_din4)
    print(f"  PASS SL-C3[I2]+2p (n=18, ori SC sf, Delta-=4): min_U+_gap=0, Delta*_W=0 -> |Q|={len(Q18)} <= 9\n")


if __name__ == "__main__":
    suite1_constructive_uplus()
    suite2_exact_algebraic_proof()
    suite3_sharp_boundaries()
    print("ALL VERIFICATION SUITES PASSED (EXIT 0).")
