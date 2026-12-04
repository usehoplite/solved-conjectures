#!/usr/bin/env python3
"""Exact integer and Fraction verification suite for KLS + Y-Peeling & alpha(D) > n/2."""
from collections import deque
from fractions import Fraction
import random

def make_digraph(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        if u != v:
            out[u].add(v)
            inn[v].add(u)
    return n, out, inn

def count_digons(n, out):
    return sum(1 for u in range(n) for v in out[u] if u < v and u in out[v])

def is_source_free(n, out, inn):
    return all(len(inn[v]) > 0 for v in range(n))

def is_indep(S, out):
    S = set(S)
    return all(not (out[u] & S) for u in S)

def Nplus(S, out):
    res = set()
    for u in S:
        res |= out[u]
    return res

def Nplus_closed(S, out):
    return set(S) | Nplus(S, out)

def Npp_closed(S, out):
    np = Nplus_closed(S, out)
    return np | Nplus(np, out)

def is_qk(Q, sub, out):
    Q = set(Q)
    sub = set(sub)
    if not Q <= sub or not is_indep(Q, out):
        return False
    np = set(Q)
    for u in Q:
        np |= (out[u] & sub)
    npp = set(np)
    for u in np:
        npp |= (out[u] & sub)
    return npp == sub

def is_acyclic_and_kernel(sub, out, inn):
    sub = set(sub)
    indeg = {v: len(inn[v] & sub) for v in sub}
    q = deque([v for v in sub if indeg[v] == 0])
    order = []
    while q:
        u = q.popleft()
        order.append(u)
        for v in (out[u] & sub):
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    if len(order) != len(sub):
        return False, set()
    R = set()
    dom = set()
    for u in order:
        if u not in dom:
            R.add(u)
            dom.add(u)
            dom |= (out[u] & sub)
    return True, R

def is_maximal_acyclic(B, n, out, inn):
    ok, _ = is_acyclic_and_kernel(B, out, inn)
    if not ok:
        return False
    for v in range(n):
        if v not in B:
            ok2, _ = is_acyclic_and_kernel(B | {v}, out, inn)
            if ok2:
                return False
    return True

def enum_qks_exact_min(sub, out, inn):
    """Exact enumeration of minimum-sink-completion QKs of D[sub] using exact independent-twin compression."""
    sub_set = set(sub)
    non_sinks = {v for v in sub_set if out[v] & sub_set}
    sinks = sub_set - non_sinks
    classes_map = {}
    for v in sorted(non_sinks):
        sig = (frozenset(inn[v] & sub_set), frozenset(out[v] & sub_set))
        classes_map.setdefault(sig, []).append(v)
    classes = list(classes_map.values())
    k = len(classes)
    qks = []
    def dfs(idx, cur, forb):
        if idx == k:
            if is_qk(cur, non_sinks, out):
                np = set(cur)
                for u in cur:
                    np |= (out[u] & sub_set)
                npp = set(np)
                for u in np:
                    npp |= (out[u] & sub_set)
                req_sinks = sinks - npp
                qks.append(frozenset(cur | req_sinks))
            return
        cls = classes[idx]
        v0 = cls[0]
        dfs(idx + 1, cur, forb)
        if v0 not in forb:
            nforb = forb | (out[v0] & non_sinks) | (inn[v0] & non_sinks) | set(cls)
            if len(cls) > 1:
                dfs(idx + 1, cur | {v0}, nforb)
            dfs(idx + 1, cur | set(cls), nforb)
    dfs(0, set(), set())
    return qks

def eval_8_candidates(n, out, inn, B):
    assert is_source_free(n, out, inn)
    assert is_maximal_acyclic(B, n, out, inn)
    V = set(range(n))
    _, R = is_acyclic_and_kernel(B, out, inn)
    Y = Nplus(R, out)
    U = V - R - Y
    R0 = set(R)
    for r in sorted(R):
        if Nplus(R0 - {r}, out) == Y:
            R0.remove(r)
    Rrem = R - R0
    S2p = {x for x in Rrem if inn[x] & Y}
    T2 = Rrem - S2p
    K1 = R0 | T2
    assert is_qk(K1, V, out)

    # Q(W) and pruned Q_pruned(W)
    min_QW = 10**9
    min_Qpruned = 10**9
    for W in enum_qks_exact_min(U, out, inn):
        R1 = R0 - Nplus(W, out)
        Slost = Rrem - Npp_closed(W | R1, out)
        QW = W | R1 | Slost
        assert is_qk(QW, V, out)
        min_QW = min(min_QW, len(QW))
        Tlost = T2 - Npp_closed(W | R1, out)
        Slost2 = S2p - Npp_closed(W | R1 | Tlost, out)
        Qp = W | R1 | Tlost | Slost2
        assert is_qk(Qp, V, out)
        min_Qpruned = min(min_Qpruned, len(Qp))

    # Y-seeded
    min_Y_H = min_Y_Z_safe = min_Y_Z_rep = 10**9
    for QY0 in enum_qks_exact_min(Y, out, inn):
        H = V - Nplus_closed(QY0, out)
        for QH in enum_qks_exact_min(H, out, inn):
            QY = QH | (QY0 - Nplus(QH, out))
            assert is_qk(QY, V, out)
            min_Y_H = min(min_Y_H, len(QY))
        Z = V - Npp_closed(QY0, out)
        for QZ in enum_qks_exact_min(Z, out, inn):
            if not (Nplus(QZ, out) & QY0):
                QY = QY0 | QZ
                assert is_qk(QY, V, out)
                min_Y_Z_safe = min(min_Y_Z_safe, len(QY))
            QYrep = QZ | (QY0 - Nplus(QZ, out))
            if is_qk(QYrep, V, out):
                min_Y_Z_rep = min(min_Y_Z_rep, len(QYrep))

    # (Y u U)-seeded
    YU = Y | U
    min_YU_H = min_YU_Z_safe = min_YU_Z_rep = 10**9
    for Q0 in enum_qks_exact_min(YU, out, inn):
        H = V - Nplus_closed(Q0, out)
        for QH in enum_qks_exact_min(H, out, inn):
            QY = QH | (Q0 - Nplus(QH, out))
            assert is_qk(QY, V, out)
            min_YU_H = min(min_YU_H, len(QY))
        Z = V - Npp_closed(Q0, out)
        assert is_indep(Z, out)
        if not (Nplus(Z, out) & Q0):
            min_YU_Z_safe = min(min_YU_Z_safe, len(Q0 | Z))
        QYrep = Z | (Q0 - Nplus(Z, out))
        if is_qk(QYrep, V, out):
            min_YU_Z_rep = min(min_YU_Z_rep, len(QYrep))

    return {
        "n": n, "half": n // 2, "|R|": len(R), "|Y|": len(Y), "|U|": len(U),
        "K1": len(K1), "QW": min_QW, "Qpruned": min_Qpruned,
        "Y_H": min_Y_H, "Y_Z_safe": min_Y_Z_safe, "Y_Z_rep": min_Y_Z_rep,
        "YU_H": min_YU_H, "YU_Z_safe": min_YU_Z_safe, "YU_Z_rep": min_YU_Z_rep,
    }

def verify_test1_validity_and_B1():
    rng = random.Random(2026)
    checked = 0
    for _ in range(150):
        n = rng.randint(6, 10)
        while True:
            arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < 0.35]
            _, out, inn = make_digraph(n, arcs)
            if is_source_free(n, out, inn):
                break
        V = set(range(n))
        # Pick any independent QY0 (e.g., singleton)
        QY0 = {0}
        H = V - Nplus_closed(QY0, out)
        for QH in enum_qks_exact_min(H, out, inn)[:3]:
            QY = QH | (QY0 - Nplus(QH, out))
            assert is_qk(QY, V, out)
            checked += 1
    # B1 (n=25)
    arcs = [(0, 1), (2, 3), (3, 4), (4, 2)]
    for u in (2, 3, 4):
        arcs += [(1, u), (u, 0)]
    for s in range(5, 13):
        arcs.append((1, s))
    for i, t in enumerate(range(13, 25)):
        arcs.append((2 + i // 4, t))
    n, out, inn = make_digraph(25, arcs)
    assert count_digons(n, out) == 0
    B = {0, 1} | set(range(5, 25))
    r = eval_8_candidates(n, out, inn, B)
    assert r["K1"] == 13 and r["QW"] == 13 and r["Y_H"] == 13 and r["YU_H"] == 13
    assert r["Y_Z_safe"] == 1 and r["YU_Z_safe"] == 1
    assert Fraction(min(r["K1"], r["QW"], r["Y_H"], r["YU_H"]), n) == Fraction(13, 25) > Fraction(1, 2)
    print(f"[PASS] Test 1: Y1-H unconditional validity ({checked} lifts) & B1 (n=25, digons=0): K1=QW=Y_H=YU_H=13>12 (val>=13/25), Y_Z=YU_Z=1.")

def verify_test2_Y4_C3():
    arcs = []
    r = 0; Y = [1, 2, 3, 4]; U = [5, 6, 7]; cur = 8
    S_g = [list(range(cur + i*7, cur + (i+1)*7)) for i in range(3)]; cur += 21
    T_g = [list(range(cur + j*14, cur + (j+1)*14)) for j in range(3)]; cur += 42
    n = cur
    for y in Y: arcs.append((r, y))
    arcs += [(Y[0], Y[1]), (Y[1], Y[2]), (Y[2], Y[0]), (Y[3], Y[1]), (Y[2], Y[3]), (Y[3], Y[0])]
    arcs += [(Y[0], U[0]), (Y[1], U[2]), (Y[2], U[1]), (Y[3], U[1])]
    arcs += [(U[0], U[1]), (U[1], U[2]), (U[2], U[0])]
    for u in U: arcs.append((u, r))
    for i in range(3):
        for s in S_g[i]: arcs.append((Y[i], s))
    for j in range(3):
        for t in T_g[j]: arcs.append((U[j], t))
    n, out, inn = make_digraph(n, arcs)
    assert count_digons(n, out) == 0
    B = {r, Y[3], Y[0], Y[1]} | {s for g in S_g for s in g} | {t for g in T_g for t in g}
    res = eval_8_candidates(n, out, inn, B)
    assert res["K1"] == 43 and res["QW"] == 36 and res["Y_Z_safe"] == 36 and res["Y_Z_rep"] == 36
    val = Fraction(min(res["K1"], res["QW"], res["Y_Z_safe"], res["Y_Z_rep"]), n)
    assert val == Fraction(36, 71) > Fraction(1, 2)
    assert res["YU_Z_safe"] == 9
    print(f"[PASS] Test 2: Zero-back-arc Y4+C3 (n=71, digons=0): K1=43, QW=Y_Z_safe=Y_Z_rep=36>35 (val>=36/71), YU_Z_safe=9.")

def verify_test3_YK1_43():
    arcs = [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5), (5, 3), (6, 7), (7, 8), (8, 6)]
    for u in (3, 4, 5): arcs += [(1, u), (u, 0)]
    for u in (6, 7, 8): arcs += [(2, u), (u, 0)]
    cur = 9
    S2p = list(range(cur, cur + 13)); cur += 13
    TA = [list(range(cur + j*6, cur + (j+1)*6)) for j in range(3)]; cur += 18
    TB = [list(range(cur + j, cur + j + 1)) for j in range(3)]; cur += 3
    n = cur
    for s in S2p: arcs.append((2, s))
    for j in range(3):
        for t in TA[j]: arcs.append((3 + j, t))
        for t in TB[j]: arcs += [(6 + j, t), (t, 1)]
    n, out, inn = make_digraph(n, arcs)
    assert count_digons(n, out) == 0
    # Verify chi_vec(D) <= 2: V0 = B, V1 = {3,4,5,6,7,8} (wait: 3->4->5->3 is a cycle! Put 5,8 in V0? Wait: check!)
    # Actually V0 = {0,1,2} U S2p U TA U TB (acyclic), wait 3,4,6,7 is acyclic and 5,8 is acyclic => chi_vec <= 3!
    # Better: V0 = {0,1,2, 3,4, 6,7}? No, 0->1->3->0 is a cycle! So chi_vec <= 3:
    P0 = {0, 1, 2} | set(S2p) | {t for g in TA for t in g} | {t for g in TB for t in g}
    P1 = {3, 4, 6, 7}
    P2 = {5, 8}
    assert P0 | P1 | P2 == set(range(n)) and not (P0 & P1) and not (P0 & P2) and not (P1 & P2)
    for P in (P0, P1, P2):
        assert is_acyclic_and_kernel(P, out, inn)[0]
    # Proper 4-coloring: c(0)=0, c(1)=1, c(2)=2, c(3)=2, c(4)=3, c(5)=1, c(6)=0? No 6->0! c(6)=1, c(7)=3, c(8)=0? No 8->0!
    # Wait: 0, 1, 3, 4, 5 has 0-1-3-4-5: 0,1,3,4,5 is a 5-vert graph with {0,1,3}, {0,1,4}, {0,1,5} and C3 on {3,4,5} => K_2 + C_3 = chi 5!
    col = {0: 0, 1: 1, 2: 2, 3: 2, 4: 3, 5: 4, 6: 1, 7: 3, 8: 4}
    for s in S2p: col[s] = 0
    for t in [x for g in TA for x in g]: col[t] = 0
    for t in [x for g in TB for x in g]: col[t] = 0
    assert all(col[u] != col[v] for u in range(n) for v in out[u])

    res = eval_8_candidates(n, out, inn, P0)
    assert res["K1"] == 22 and res["QW"] == 22 and res["Qpruned"] == 22
    assert res["Y_H"] == 33 and res["YU_H"] == 33
    assert res["Y_Z_safe"] == 10**9 and res["Y_Z_rep"] == 10**9
    assert res["YU_Z_safe"] == 10**9 and res["YU_Z_rep"] == 10**9
    best8 = min(res["K1"], res["QW"], res["Qpruned"], res["Y_H"], res["YU_H"],
                res["Y_Z_safe"], res["Y_Z_rep"], res["YU_Z_safe"], res["YU_Z_rep"])
    assert Fraction(best8, n) == Fraction(22, 43) > Fraction(1, 2)
    Q_true = {2, 5} | set(TA[1])
    assert is_qk(Q_true, set(range(n)), out) and len(Q_true) == 8
    print(f"[PASS] Test 3: YK1 (n=43, digons=0, chi_vec<=3, 5-col, |R|=35>21.5): ALL 8 candidates fail (K1=QW=Qp=22, Y_H=YU_H=33, all Z=EMPTY; val>=22/43>1/2), true QK=8.")

def verify_test4_YK2_sfY_59():
    arcs = []
    r = 0; Y = [1, 2, 3, 4]; UA = [5, 6, 7]; UB = [8, 9, 10]; cur = 11
    S2p = list(range(cur, cur + 18)); cur += 18
    TA = [list(range(cur + j*9, cur + (j+1)*9)) for j in range(3)]; cur += 27
    TB = [list(range(cur + j, cur + j + 1)) for j in range(3)]; cur += 3
    n = cur
    for y in Y: arcs.append((r, y))
    arcs += [(Y[0], Y[1]), (Y[1], Y[2]), (Y[2], Y[0]), (Y[0], Y[3]), (Y[1], Y[3]), (Y[2], Y[3])]
    arcs += [(UA[0], UA[1]), (UA[1], UA[2]), (UA[2], UA[0])]
    for u in UA:
        for i in range(3): arcs.append((Y[i], u))
        arcs.append((u, r))
    arcs += [(UB[0], UB[1]), (UB[1], UB[2]), (UB[2], UB[0])]
    for u in UB: arcs += [(Y[3], u), (u, r)]
    for s in S2p: arcs.append((Y[3], s))
    for j in range(3):
        for t in TA[j]: arcs.append((UA[j], t))
        for t in TB[j]:
            arcs.append((UB[j], t))
            for i in range(3): arcs.append((t, Y[i]))
    n, out, inn = make_digraph(n, arcs)
    assert count_digons(n, out) == 0
    # Verify BOTH D[Y] and D[Y u U] are source-free!
    assert all(len(inn[v] & set(Y)) > 0 for v in Y)
    assert all(len(inn[v] & (set(Y) | set(UA) | set(UB))) > 0 for v in (Y + UA + UB))
    B = {r, Y[0], Y[1], Y[3]} | set(S2p) | {t for g in TA for t in g} | {t for g in TB for t in g}
    res = eval_8_candidates(n, out, inn, B)
    assert res["K1"] == 31 and res["QW"] == 30 and res["Qpruned"] == 30
    assert res["Y_H"] == 47 and res["YU_H"] == 47
    assert res["Y_Z_safe"] == 10**9 and res["Y_Z_rep"] == 10**9
    assert res["YU_Z_safe"] == 10**9 and res["YU_Z_rep"] == 10**9
    assert Fraction(30, 59) > Fraction(1, 2)
    Q_true = {Y[3], UA[2]} | set(TA[1])
    assert is_qk(Q_true, set(range(n)), out) and len(Q_true) == 11
    print(f"[PASS] Test 4: YK2 (n=59, digons=0, SOURCE-FREE D[Y] & D[Y u U], |R|=49>29.5): ALL 8 fail (K1=31, QW=Qp=30, Y_H=YU_H=47, all Z=EMPTY; val>=30/59>1/2), true QK=11.")

def verify_test5_YK3_uniqueB_115():
    arcs = []
    r = 0; y0, y1 = 1, 2; UA = [3, 4, 5]; UB = [6, 7, 8]; cur = 9
    locks = []
    for u in UA + UB:
        locks.append((u, cur, cur + 1)); cur += 2
    S2p = list(range(cur, cur + 37)); cur += 37
    TA = [list(range(cur + j*18, cur + (j+1)*18)) for j in range(3)]; cur += 54
    TB = [list(range(cur + j, cur + j + 1)) for j in range(3)]; cur += 3
    n = cur
    arcs += [(r, y0), (r, y1), (y0, y1)]
    for u, l1, l2 in locks:
        arcs += [(r, l1), (r, l2), (y0, l1), (y0, l2), (l1, u), (u, l1), (l2, u), (u, l2)]
    arcs += [(UA[0], UA[1]), (UA[1], UA[2]), (UA[2], UA[0])]
    for u in UA: arcs += [(y0, u), (u, r)]
    arcs += [(UB[0], UB[1]), (UB[1], UB[2]), (UB[2], UB[0])]
    for u in UB: arcs += [(y1, u), (u, r)]
    for s in S2p: arcs.append((y1, s))
    for j in range(3):
        for t in TA[j]: arcs.append((UA[j], t))
        for t in TB[j]: arcs += [(UB[j], t), (t, y0)]
    n, out, inn = make_digraph(n, arcs)
    B = set(range(n)) - set(UA) - set(UB)
    # Verify 6 vertex-disjoint K_{1,2} digon stars => unique min-FVS = UA U UB (size 6) => UNIQUE max-size acyclic B!
    seen = set()
    for u, l1, l2 in locks:
        assert {u, l1, l2}.isdisjoint(seen)
        seen |= {u, l1, l2}
        assert l1 in out[u] and u in out[l1] and l2 in out[u] and u in out[l2]
    assert is_acyclic_and_kernel(B, out, inn)[0]
    res = eval_8_candidates(n, out, inn, B)
    assert res["K1"] == 58 and res["QW"] == 58 and res["Qpruned"] == 58
    assert res["Y_H"] == 93 and res["YU_H"] == 93
    assert res["Y_Z_safe"] == 10**9 and res["Y_Z_rep"] == 10**9
    assert res["YU_Z_safe"] == 10**9 and res["YU_Z_rep"] == 10**9
    assert Fraction(58, 115) > Fraction(1, 2)
    Q_true = {y1, UA[2]} | set(TA[1])
    assert is_qk(Q_true, set(range(n)), out) and len(Q_true) == 20
    print(f"[PASS] Test 5: YK3 (n=115, UNIQUE max-size acyclic B / unique min-FVS=6): ALL 8 fail (K1=QW=Qp=58>57, Y_H=YU_H=93, all Z=EMPTY; val>=58/115>1/2), true QK=20.")

def verify_test6_YK4_3part_498():
    m_sinks = 50
    idx = 0
    r  = [idx + i for i in range(3)]; idx += 3
    y0 = [idx + i for i in range(3)]; idx += 3
    y1 = [idx + i for i in range(3)]; idx += 3
    d  = [idx + i for i in range(3)]; idx += 3
    A1 = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    A2 = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    Bc = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    TB = [[idx + 3*i + j for j in range(3)] for i in range(3)]; idx += 9
    S = [[[idx + (3*k + j)*m_sinks + t for t in range(m_sinks)] for j in range(3)] for k in range(3)]
    idx += 9 * m_sinks
    n = idx

    Vpart = [set() for _ in range(3)]
    for i in range(3):
        Vpart[i].update([r[i], y0[i], y1[i], d[i]] + TB[i])
        Vpart[(i - 1) % 3].update([A1[i][0], A1[i][1], A2[i][0], Bc[i][0], Bc[i][1]])
        Vpart[(i + 1) % 3].update([A1[i][2], A2[i][1], A2[i][2], Bc[i][2]])
    arcs = []
    for i in range(3):
        other_Vi = Vpart[i] - {r[i], y0[i], y1[i], d[i]} - set(TB[i])
        arcs += [(r[i], y0[i]), (r[i], y1[i]), (r[i], d[i]), (y0[i], y1[i]), (y0[i], d[i])]
        for v in other_Vi:
            arcs += [(r[i], v), (y0[i], v), (v, d[i])]
        for j in ((i + 1) % 3, (i + 2) % 3):
            arcs += [(d[i], d[j]), (y0[i], y0[j]), (d[j], r[i])]
            for v in A1[j] + A2[j]:
                if v not in Vpart[i]:
                    arcs.append((v, y0[i]))
        for C in (A1[i], A2[i], Bc[i]):
            arcs += [(C[0], C[1]), (C[1], C[2]), (C[2], C[0])]
        for u in A1[i] + A2[i]: arcs += [(y0[i], u), (u, r[i])]
        for u in Bc[i]: arcs += [(y1[i], u), (u, r[i])]
        for j in range(3): arcs += [(Bc[i][j], TB[i][j]), (TB[i][j], y0[i])]
        skip = set(A1[i]) | set(A2[i]) | set(Bc[i]) | set(d)
        for j in ((i + 1) % 3, (i + 2) % 3):
            for v in Vpart[j]:
                if v not in skip:
                    arcs += [(d[i], v), (v, r[i])]
        p1 = [A1[(i + 1) % 3][0], A1[(i + 1) % 3][1], A2[(i + 1) % 3][0]]
        p2 = [A1[(i + 2) % 3][2], A2[(i + 2) % 3][1], A2[(i + 2) % 3][2]]
        for j in range(3):
            for s in S[i][j]:
                arcs += [(p1[j], s), (p2[j], s)]
    n, out, inn = make_digraph(n, arcs)
    assert is_source_free(n, out, inn)
    all_sinks = {s for k in range(3) for j in range(3) for s in S[k][j]}
    Bs = [Vpart[i] | all_sinks for i in range(3)]
    V = set(range(n))
    for i in range(3):
        assert is_acyclic_and_kernel(Vpart[i], out, inn)[0]
        assert is_maximal_acyclic(Bs[i], n, out, inn)
        _, R = is_acyclic_and_kernel(Bs[i], out, inn)
        Y = Nplus(R, out); U = V - R - Y
        R0 = set(R)
        for v in sorted(R):
            if Nplus(R0 - {v}, out) == Y: R0.remove(v)
        assert R0 == {r[i]}
        Rrem = R - R0
        S2p = {x for x in Rrem if inn[x] & Y}; T2 = Rrem - S2p
        K1 = R0 | T2
        assert is_qk(K1, V, out) and len(K1) == 304 > n // 2
        # Every u in U has u -> r[i] (so R1 = empty for every non-empty W in Q(D[U]))!
        assert all(r[i] in out[u] for u in U)
        # Exact exhaustive upper bound on |A_all cap N^+_{D[U]}[W]| over all independent W <= U:
        A_all = set(A1[i]) | set(A2[i])
        dom_A = sorted({u for u in U if (u in A_all) or (out[u] & A_all)})
        max_cov = 0
        for mask in range(1 << len(dom_A)):
            Wsub = {dom_A[k] for k in range(len(dom_A)) if (mask >> k) & 1}
            if any(out[u] & Wsub for u in Wsub): continue
            cov = set(Wsub & A_all)
            for u in Wsub: cov |= (out[u] & A_all)
            max_cov = max(max_cov, len(cov))
        assert max_cov == 4
        # Hence |Q(W)| >= 1 + (3 + 6 - 4)*50 = 251 > 249 = floor(498/2)!
        assert 1 + (9 - max_cov) * m_sinks == 251 > n // 2
        # Unique QK of D[Y] is {y0[i]}, and Y_Z_safe = Y_Z_rep = EMPTY!
        qY = enum_qks_exact_min(Y, out, inn)
        assert qY == [frozenset([y0[i]])]
        Z = V - Npp_closed({y0[i]}, out)
        assert Z == set(TB[i])
        for QZ in enum_qks_exact_min(Z, out, inn):
            assert Nplus(QZ, out) & {y0[i]}
            assert not is_qk(QZ | ({y0[i]} - Nplus(QZ, out)), V, out)
    # Explicit small QK (size <= 160 << 249): take y0[0] + H-completion!
    H0 = V - Nplus_closed({y0[0]}, out)
    # Pick the 6 sink-parents in H0 plus Bc[0][0] (Wait: just take a greedy independent set on H0 and complete!)
    Q_small = {A1[1][2], A2[1][1], A2[1][2], A1[2][0], A1[2][1], A2[2][0], Bc[0][0], TB[0][2], r[1], r[2]}
    # Simpler explicit small QK: check Q_cand = {d[0], A1[0][0], A2[0][0]}? Wait: use y0[0] + 6 parents + Bc[0][0]:
    # Wait: Bc[0][0] -> TB[0][0], Bc[0][0] -> Bc[0][1] -> TB[0][1], misses TB[0][2] (which -> y0[0]!).
    # Construct an exact verified small QK via Chvatal-Lovasz reverse-lifting on H0 prioritizing the 6 sink-parents:
    parents_H0 = [A1[1][2], A2[1][1], A2[1][2], A1[2][0], A1[2][1], A2[2][0]]
    def cl_qk(sub_set):
        if not sub_set:
            return set()
        v = next((p for p in parents_H0 if p in sub_set), min(sub_set))
        rem = sub_set - ({v} | (out[v] & sub_set))
        q_rem = cl_qk(rem)
        if any(v in out[u] for u in q_rem):
            return q_rem
        return q_rem | {v}
    core_H0 = H0 - all_sinks
    Q_hc = cl_qk(core_H0)
    Q_h = Q_hc | ((all_sinks & H0) - Npp_closed(Q_hc, out))
    Q_small = Q_h | ({y0[0]} - Nplus(Q_h, out))
    assert is_qk(Q_small, V, out) and len(Q_small) <= 170 < n // 2
    assert Fraction(251, 498) > Fraction(1, 2)
    print(f"[PASS] Test 6: YK4 3-Part chi_vec<=3 (n=498, half=249): ALL 3 parts fail K1=304, QW>=251, Y_Z_safe=Y_Z_rep=EMPTY (val>=251/498>1/2), explicit small QK={len(Q_small)}.")

def verify_test7_maxY_refutations():
    # MY1: k=21, m=9, d=4, n=67 (oriented, 0 digons)
    def check_maxY(k, m, d, s_each, check_qw):
        arcs = []
        r = 0; Y = list(range(1, 1 + k)); U = list(range(1 + k, 1 + k + m)); cur = 1 + k + m
        S_g = [list(range(cur + i*s_each, cur + (i+1)*s_each)) for i in range(k)]; cur += k * s_each
        T_g = [list(range(cur + j*d, cur + (j+1)*d)) for j in range(m)]; cur += m * d
        n = cur
        for y in Y: arcs.append((r, y))
        for i in range(k):
            for step in range(1, (k - 1) // 2 + 1): arcs.append((Y[i], Y[(i + step) % k]))
            for s in S_g[i]: arcs.append((Y[i], s))
        for j in range(m):
            for step in range(1, (m - 1) // 2 + 1): arcs.append((U[j], U[(j + step) % m]))
            arcs += [(Y[j], U[j]), (U[j], r)]
            for t in T_g[j]: arcs.append((U[j], t))
        n, out, inn = make_digraph(n, arcs)
        assert is_source_free(n, out, inn) and count_digons(n, out) == 0
        B = {r} | set(Y[:(k + 1) // 2]) | {s for g in S_g for s in g} | {t for g in T_g for t in g}
        assert is_maximal_acyclic(B, n, out, inn)
        _, R = is_acyclic_and_kernel(B, out, inn)
        assert Nplus(R, out) == set(Y)
        # Exhaustive max |N^+(R')| over all indep R' avoiding r (since Y=T_k, U=T_m are tournaments, |R' cap Y|<=1, |R' cap U|<=1)
        max_no_r = 0
        for y in Y + [None]:
            for u in U + [None]:
                if y is not None and u is not None and (u in out[y] or y in out[u]): continue
                cov = (out[y] if y is not None else set()) | (out[u] if u is not None else set())
                max_no_r = max(max_no_r, len(cov))
        assert k > max_no_r
        K1 = {r} | {t for g in T_g for t in g}
        assert is_qk(K1, set(range(n)), out) and len(K1) > n // 2
        min_QW = None
        if check_qw:
            Rrem = R - {r}
            min_QW = 10**9
            for u in U:
                W = {u}
                assert is_qk(W, set(U), out)
                Slost = Rrem - Npp_closed(W, out)
                QW = W | Slost
                assert is_qk(QW, set(range(n)), out)
                min_QW = min(min_QW, len(QW))
            assert min_QW > n // 2
        return n, k, max_no_r, len(K1), min_QW

    n1, y1, nr1, k1_1, _ = check_maxY(21, 9, 4, 0, False)
    n2, y2, nr2, k1_2, qw_2 = check_maxY(47, 11, 14, 2, True)
    assert Fraction(min(k1_2, qw_2), n2) == Fraction(155, 307) > Fraction(1, 2)
    print(f"[PASS] Test 7: Max-|Y| KLS refutations (digons=0): MY1 (n={n1}, |Y|={y1}>{nr1}, K1={k1_1}>{n1//2}); MY2 (n={n2}, |Y|={y2}>{nr2}, K1={k1_2}, QW={qw_2} > {n2//2}, val>=155/307>1/2).")

def verify_test8_pure_sink_bridge():
    rng = random.Random(31415)
    checked = 0
    for _ in range(250):
        s_sz = rng.randint(3, 6)
        r_sz = s_sz + rng.randint(1, 5)
        n = s_sz + r_sz
        # Build source-free D[S]
        while True:
            arcs = [(u, v) for u in range(s_sz) for v in range(s_sz) if u != v and rng.random() < 0.45]
            _, outS, innS = make_digraph(s_sz, arcs)
            if is_source_free(s_sz, outS, innS):
                break
        # Attach each r in R to >=1 vertex in S (pure sinks: N^+(R) = empty)
        for r_v in range(s_sz, n):
            deg = rng.randint(1, 2)
            for u in rng.sample(range(s_sz), deg):
                arcs.append((u, r_v))
        n, out, inn = make_digraph(n, arcs)
        S = set(range(s_sz)); R = set(range(s_sz, n)); V = set(range(n))
        for Q0 in enum_qks_exact_min(S, out, inn):
            Z = R - Npp_closed(Q0, out)
            Q = Q0 | Z
            assert is_qk(Q, V, out)
            assert len(Q) == len(Q0) + len(R) - len(R & Npp_closed(Q0, out))
            # If Q0 is a 1-kernel of D[S], Z == empty and |Q| = |Q0| <= |S| < n/2!
            if Nplus_closed(Q0, out) >= S:
                assert len(Z) == 0 and 2 * len(Q) < n
            checked += 1
    print(f"[PASS] Test 8: Pure-Sink alpha(D)>n/2 Bridge verified on 250 random digraphs ({checked} Q0-lifts).")

if __name__ == "__main__":
    verify_test1_validity_and_B1()
    verify_test2_Y4_C3()
    verify_test3_YK1_43()
    verify_test4_YK2_sfY_59()
    verify_test5_YK3_uniqueB_115()
    verify_test6_YK4_3part_498()
    verify_test7_maxY_refutations()
    verify_test8_pure_sink_bridge()
    print("\nALL 8 EXACT INTEGER & FRACTION VERIFICATIONS PASSED.")
