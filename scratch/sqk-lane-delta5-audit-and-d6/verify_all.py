#!/usr/bin/env python3
"""
Independent exact integer verification for:
  Suite 1: Theorem 1 (Theorem U+) + Theorem 2B (O(n^3) Full Integral SQK for Delta^+(D) <= 5)
           + unified digon/sink inequality (dagger) invariants
  Suite 2: Theorem 2 (Lemmas 2.1-2.5) exact integer verification (0 survivors)
  Suite 3: Target 2 — Directed-Arc Theorem U+ & Theorem U++ exact boundary at Delta^+(D) = 6
"""
import random
import sys


class Digraph:
    def __init__(self, n):
        self.n = n
        self.out = [set() for _ in range(n)]
        self.inn = [set() for _ in range(n)]

    def add_arc(self, u, v):
        if u != v:
            self.out[u].add(v)
            self.inn[v].add(u)

    def d_out(self, u):
        return len(self.out[u])

    def d_in(self, u):
        return len(self.inn[u])

    def source_free(self):
        return all(len(self.inn[i]) > 0 for i in range(self.n))

    def max_dout(self):
        return max((len(self.out[i]) for i in range(self.n)), default=0)

    def is_oriented(self):
        for u in range(self.n):
            for v in self.out[u]:
                if u in self.out[v]:
                    return False
        return True


def eval_v(D, v):
    np = {v} | D.out[v]
    S = {w for w in range(D.n) if w not in np and D.inn[w].issubset(np)}
    nS = set()
    for s in S:
        nS |= D.out[s]
    T = nS - (np | S)
    U = np | S | T
    a1 = 0 if v in nS else 1
    delta = len(S) - D.d_out(v)
    uplus_gap = delta - len(T)
    return np, S, T, U, a1, delta, uplus_gap


def audit_dagger(D):
    for u in range(D.n):
        if D.d_out(u) == 0:
            continue
        _, Su, Tu, _, _, _, _ = eval_v(D, u)
        for x in D.out[u]:
            if D.d_out(x) == 0:
                continue
            _, Sx, _, _, _, _, _ = eval_v(D, x)
            Ax = D.out[x] & Su
            Bx = D.out[x] - Su
            SA = {w for w in Sx if D.inn[w].issubset(Ax)}
            SB = Sx - SA
            assert (SA - {u}).issubset(Tu), f"SA\\{{u}} not subset of T(u) at ({u},{x})"
            union_B = set()
            sum_cy = 0
            for y in Bx:
                Ay = D.out[y] & Sx
                union_B |= Ay
                sum_cy += len(Ay)
            assert SB == union_B, f"SB != union Ay at ({u},{x})"
            assert len(Sx) <= (1 if u in SA else 0) + len(SA - {u}) + sum_cy


def verify_qk(D, Q):
    assert 2 * len(Q) <= D.n, f"|Q|={len(Q)} > floor({D.n}/2)"
    nQ = set()
    for q in Q:
        assert len(D.out[q] & Q) == 0, f"Q not independent at {q}"
        nQ |= D.out[q]
    n2Q = set()
    for x in nQ:
        n2Q |= D.out[x]
    cov = Q | nQ | n2Q
    assert len(cov) == D.n, f"Uncovered vertices: {set(range(D.n)) - cov}"


def solve_uplus(D):
    if D.n == 0:
        return set()
    assert D.source_free()
    best = None
    for v in range(D.n):
        if D.d_out(v) == 0:
            continue
        info = eval_v(D, v)
        if best is None or info[6] < best[0]:
            best = (info[6], v, info)
    assert best is not None and best[0] <= 1, f"Theorem 2 violated: min gap {best}"
    _, v, (np, S, T, U, a1, delta, gap) = best

    H = set(range(D.n)) - U
    Q_cur = set()
    # Airtight CSC
    while True:
        src = None
        for w in H:
            if len(D.inn[w] & H) == 0:
                src = w
                break
        if src is None:
            break
        out_H = D.out[src] & H
        if len(out_H) == 0:
            H.remove(src)
        else:
            Q_cur.add(src)
            H -= ({src} | out_H)

    verts = sorted(H)
    idx = {w: i for i, w in enumerate(verts)}
    Hstar = Digraph(len(verts))
    for i, w in enumerate(verts):
        for y in D.out[w] & H:
            Hstar.add_arc(i, idx[y])
    Qstar_sub = solve_uplus(Hstar)
    Qstar = {verts[i] for i in Qstar_sub}
    Qp = Q_cur | Qstar

    if a1 == 0 or len(D.inn[v] & Qp) > 0:
        Q0 = set(S)
    else:
        S_dom = set()
        T_rem = set(T)
        while T_rem:
            t = next(iter(T_rem))
            s = next(iter(D.inn[t] & S))
            S_dom.add(s)
            T_rem -= D.out[s]
        Q0 = {v} | S_dom
    Q = Q0 | Qp
    verify_qk(D, Q)
    return Q


def make_SL_Ck_Ir_qp(k, r, q):
    n = k * r * (1 + q)
    D = Digraph(n)
    hub = lambda c, i: (c % k) * r + i
    par = lambda c, i, j: k * r + ((c % k) * r + i) * q + j
    for c in range(k):
        for i in range(r):
            u = hub(c, i)
            for ip in range(r):
                D.add_arc(u, hub(c + 1, ip))
            for j in range(q):
                p = par(c, i, j)
                D.add_arc(u, p)
                for ip in range(r):
                    if ip != i:
                        D.add_arc(p, hub(c, ip))
    return D


def make_Ck_Ir_qsinks(k, r, q):
    n = k * r * (1 + q)
    D = Digraph(n)
    hub = lambda c, i: (c % k) * r + i
    snk = lambda c, i, j: k * r + ((c % k) * r + i) * q + j
    for c in range(k):
        for i in range(r):
            u = hub(c, i)
            for ip in range(r):
                D.add_arc(u, hub(c + 1, ip))
            for j in range(q):
                D.add_arc(u, snk(c, i, j))
    return D


def make_T7_3sinks():
    D = Digraph(28)
    for c in range(7):
        for st in (1, 2, 4):
            D.add_arc(c, (c + st) % 7)
        for j in range(3):
            D.add_arc(c, 7 + 3 * c + j)
    return D


def make_Cay12_3sinks():
    D = Digraph(48)
    for u in range(12):
        for st in (1, 3, 7):
            D.add_arc(u, (u + st) % 12)
        for j in range(3):
            D.add_arc(u, 12 + 3 * u + j)
    return D


def exact_min_rep(D, S, need1, need2):
    need1 = list(need1)
    need2 = list(need2)
    if not need1 and not need2:
        return 0
    S = list(S)
    idx1 = {v: i for i, v in enumerate(need1)}
    idx2 = {v: i for i, v in enumerate(need2)}
    c1 = [0] * len(S)
    c2 = [0] * len(S)
    for i, s in enumerate(S):
        if s in idx2:
            c2[i] |= 1 << idx2[s]
        for y in D.out[s]:
            if y in idx1:
                c1[i] |= 1 << idx1[y]
            for z in D.out[y]:
                if z in idx2:
                    c2[i] |= 1 << idx2[z]
    r1 = (1 << len(need1)) - 1
    r2 = (1 << len(need2)) - 1
    used = [False] * len(S)
    forced = 0
    changed = True
    while changed:
        changed = False
        for b in range(len(need1)):
            if not ((r1 >> b) & 1):
                continue
            cands = [i for i in range(len(S)) if not used[i] and ((c1[i] >> b) & 1)]
            assert len(cands) > 0
            if len(cands) == 1:
                i = cands[0]
                used[i] = True
                forced += 1
                r1 &= ~c1[i]
                r2 &= ~c2[i]
                changed = True
        for b in range(len(need2)):
            if not ((r2 >> b) & 1):
                continue
            cands = [i for i in range(len(S)) if not used[i] and ((c2[i] >> b) & 1)]
            assert len(cands) > 0
            if len(cands) == 1:
                i = cands[0]
                used[i] = True
                forced += 1
                r1 &= ~c1[i]
                r2 &= ~c2[i]
                changed = True
    if r1 == 0 and r2 == 0:
        return forced
    best = [len(S)]

    def dfs(rem1, rem2, cur):
        if cur >= best[0]:
            return
        if rem1 == 0 and rem2 == 0:
            best[0] = cur
            return
        # pick bit with fewest coverers
        pick_cands = None
        for b in range(len(need1)):
            if (rem1 >> b) & 1:
                cs = [i for i in range(len(S)) if not used[i] and ((c1[i] >> b) & 1)]
                if pick_cands is None or len(cs) < len(pick_cands):
                    pick_cands = cs
        for b in range(len(need2)):
            if (rem2 >> b) & 1:
                cs = [i for i in range(len(S)) if not used[i] and ((c2[i] >> b) & 1)]
                if pick_cands is None or len(cs) < len(pick_cands):
                    pick_cands = cs
        for i in pick_cands:
            used[i] = True
            dfs(rem1 & ~c1[i], rem2 & ~c2[i], cur + 1)
            used[i] = False

    dfs(r1, r2, forced)
    return best[0]


def eval_all_margins(D):
    best_up = -10**9
    best_upp = -10**9
    best_aup = -10**9
    best_aupp = -10**9
    for v in range(D.n):
        if D.d_out(v) == 0:
            continue
        np, S, T, U, a1, delta, gap = eval_v(D, v)
        best_up = max(best_up, 1 - gap)
        m_in = len(U) - 2 * exact_min_rep(D, S, T, S)
        if a1 == 0:
            m_out = len(U) - 2 * exact_min_rep(D, S, T | {v}, S)
        else:
            m_out = len(U) - 2 * (1 + exact_min_rep(D, S, T, set()))
        best_upp = max(best_upp, min(m_in, m_out))

        for x1 in D.out[v]:
            np2 = {v} | D.out[v] | D.out[x1]
            S2 = {w for w in range(D.n) if w not in np2 and D.inn[w].issubset(np2)}
            nS2 = set()
            for s in S2:
                nS2 |= D.out[s]
            T2 = nS2 - (np2 | S2)
            U2 = np2 | S2 | T2
            au = 0 if v in nS2 else 1
            ax = 0 if x1 in nS2 else 1
            S1_only = {s for s in S2 if len(D.inn[s] & D.out[x1]) == 0}
            S2_only = {s for s in S2 if len(D.inn[s] & D.out[v]) == 0}

            # Standard Directed-Arc U+ (without S_rep 2-dom shrinkage)
            nS1o = set()
            for s in S1_only:
                nS1o |= D.out[s]
            nS2o = set()
            for s in S2_only:
                nS2o |= D.out[s]
            qu = 1 + len(S2_only) + exact_min_rep(D, S2 - S2_only, T2 - nS2o, set())
            qx = 1 + len(S1_only) + exact_min_rep(D, S2 - S1_only, T2 - nS1o, set())
            m11_a = len(U2) - 2 * len(S2)
            m10_a = m11_a if ax == 0 else len(U2) - 2 * qx
            m01_a = m11_a if au == 0 else len(U2) - 2 * qu
            if au == 1:
                m00_a = len(U2) - 2 * qu
            elif ax == 0:
                m00_a = m11_a
            else:
                best_q = 10**9
                for ss in S2 & D.inn[v]:
                    base = S1_only | {ss}
                    cov = nS1o | D.out[ss]
                    q = 1 + len(base) + exact_min_rep(D, S2 - base, T2 - cov, set())
                    best_q = min(best_q, q)
                m00_a = len(U2) - 2 * best_q
            best_aup = max(best_aup, min(m11_a, m10_a, m01_a, m00_a))

            # Directed-Arc U++ (with exact S_rep)
            m11_b = len(U2) - 2 * exact_min_rep(D, S2, T2, S2)
            m10_b = (len(U2) - 2 * exact_min_rep(D, S2, T2 | {x1}, S2)) if ax == 0 else (
                len(U2) - 2 * (1 + exact_min_rep(D, S2, T2, S1_only))
            )
            m01_b = (len(U2) - 2 * exact_min_rep(D, S2, T2 | {v}, S2)) if au == 0 else (
                len(U2) - 2 * (1 + exact_min_rep(D, S2, T2, S2_only))
            )
            if au == 1:
                m00_b = len(U2) - 2 * (1 + exact_min_rep(D, S2, T2, S2_only))
            elif ax == 0:
                m00_b = len(U2) - 2 * exact_min_rep(D, S2, T2 | {v, x1}, S2)
            else:
                m00_b = len(U2) - 2 * (1 + exact_min_rep(D, S2, T2 | {v}, S1_only))
            best_aupp = max(best_aupp, min(m11_b, m10_b, m01_b, m00_b))
    return best_up, best_upp, best_aup, best_aupp


def run_suite1():
    print("=== Suite 1: Independent Audit of Theorem 1 (Theorem U+) & Theorem 2B (Delta^+ <= 5) ===")
    cases = [
        ("SL-C3[I3]+2p", make_SL_Ck_Ir_qp(3, 3, 2)),
        ("SL-C4[I3]+2p", make_SL_Ck_Ir_qp(4, 3, 2)),
        ("SL-C3[I2]+3p", make_SL_Ck_Ir_qp(3, 2, 3)),
        ("C3[I3]+2sinks", make_Ck_Ir_qsinks(3, 3, 2)),
        ("C3[I2]+3sinks", make_Ck_Ir_qsinks(3, 2, 3)),
    ]
    for name, D in cases:
        assert D.source_free() and D.max_dout() <= 5
        audit_dagger(D)
        Q = solve_uplus(D)
        print(f"  PASS {name:16s} (n={D.n:2d}, D+={D.max_dout()}) -> |Q|={len(Q)} <= {D.n // 2}")

    rng = random.Random(20261204)
    tested = 0
    for it in range(500):
        n = rng.randint(2, 35)
        mode = it % 4
        D = Digraph(n)
        num_sinks = rng.randint(0, n // 3) if mode >= 2 else 0
        W_sz = max(2, n - num_sinks)
        for v in range(n):
            u = rng.randrange(W_sz)
            if u == v:
                u = (u + 1) % W_sz
            if D.d_out(u) < 5:
                D.add_arc(u, v)
            else:
                for t in range(W_sz):
                    c = (u + t) % W_sz
                    if c != v and D.d_out(c) < 5:
                        D.add_arc(c, v)
                        break
        for u in range(W_sz):
            tgt = rng.randint(1, 5)
            for _ in range(25):
                if D.d_out(u) >= tgt:
                    break
                v = rng.randrange(n)
                if v == u or v in D.out[u]:
                    continue
                if mode in (0, 3) and u in D.out[v]:
                    continue
                D.add_arc(u, v)
        if not D.source_free() or D.max_dout() > 5:
            continue
        audit_dagger(D)
        solve_uplus(D)
        tested += 1
    print(f"  PASS {tested}/{tested} random Delta^+ <= 5 digraphs (digons & sinks, even & odd; (dagger) + solver verified)")


def run_suite2():
    print("\n=== Suite 2: Exact Integer Verification of Theorem 2 (Lemmas 2.1-2.5) ===")
    C_max = lambda e: min(5, 2 + e // 2)
    # Verify b <= 2 (d+(x) <= 4) kills all e >= 0 for v in M, c_x(v) = 2:
    for e in range(20):
        assert 2 * C_max(e) < e + 5, f"b=2 survived at e={e}"
    # Verify e = 1 fails at b = 3:
    assert 3 * C_max(1) < 1 + 6
    # Verify e >= 10 fails at b = 3:
    assert 3 * 5 < 10 + 6
    # Exhaustively verify e in 2..9 has 0 pairwise survivors under Lemma 2.4:
    L_lower = lambda c, C: (c - 1) if C <= 1 else (c - 3) * C
    survivors = 0
    for e in range(2, 10):
        cm = C_max(e)
        for c1 in range(cm, -1, -1):
            for c2 in range(c1, -1, -1):
                for c3 in range(c2, -1, -1):
                    if c1 + c2 + c3 < e + 6:
                        continue
                    sigma = c1 + c2 + c3 - (e + 6)
                    for t3 in range(min(c1, c2, c3, sigma // 2) + 1):
                        rem = sigma - 2 * t3
                        for t12 in range(rem + 1):
                            for t13 in range(rem - t12 + 1):
                                for t23 in range(rem - t12 - t13 + 1):
                                    if t12 + t13 + t3 > c1 or t12 + t23 + t3 > c2 or t13 + t23 + t3 > c3:
                                        continue
                                    q = {(0, 1): t12 + t3, (0, 2): t13 + t3, (1, 2): t23 + t3}
                                    cs = (c1, c2, c3)
                                    for C1 in range(6):
                                        for C2 in range(6):
                                            for C3 in range(6):
                                                Cs = (C1, C2, C3)
                                                ok = True
                                                for i, j in ((0, 1), (0, 2), (1, 2)):
                                                    if cs[i] >= 3 and cs[j] >= 3:
                                                        lhs = 2 + L_lower(cs[i], Cs[i]) + L_lower(cs[j], Cs[j]) - q[(i, j)] * min(Cs[i], Cs[j])
                                                        if lhs > e - 2:
                                                            ok = False
                                                            break
                                                if ok:
                                                    for i in range(3):
                                                        if cs[i] >= 3 and L_lower(cs[i], Cs[i]) > e - 2:
                                                            ok = False
                                                            break
                                                if ok:
                                                    survivors += 1
    assert survivors == 0
    print("  PASS Lemmas 2.1-2.5 exact integer verification: 0 survivors for b<=2 and e in 1..9 (all C_i in 0..5)")


def run_suite3():
    print("\n=== Suite 3: Target 2 — Exact Boundary at Delta^+(D) = 6 (U+, ArcU+, U++, ArcU++) ===")
    tests = [
        ("SL-C3[I2]+4p", make_SL_Ck_Ir_qp(3, 2, 4), (-1, 11, 4, 22)),
        ("SL-C3[I3]+3p", make_SL_Ck_Ir_qp(3, 3, 3), (-2, 12, -2, 20)),
        ("SL-C3[I4]+2p", make_SL_Ck_Ir_qp(3, 4, 2), (-1, 11, -1, 19)),
        ("T7[I1]+3sinks", make_T7_3sinks(), (-2, -2, 8, 8)),
        ("Cay(Z12,{1,3,7})+3sinks", make_Cay12_3sinks(), (-2, -2, -2, -2)),
    ]
    for name, D, expected in tests:
        assert D.source_free() and D.is_oriented() and D.max_dout() == 6
        got = eval_all_margins(D)
        assert got == expected, f"{name}: got {got}, expected {expected}"
        print(f"  PASS {name:24s} (n={D.n:2d}, D+=6, ori): U+={got[0]:+3d}, ArcU+={got[2]:+3d}, U++={got[1]:+3d}, ArcU++={got[3]:+3d}")


if __name__ == "__main__":
    run_suite1()
    run_suite2()
    run_suite3()
    print("\nALL AUDIT & DELTA^+=6 VERIFICATION SUITES PASSED (EXIT 0).")
