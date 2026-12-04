#!/usr/bin/env python3
"""Test Y-peeling variants on B1 and structured Y-defeating gadgets."""
from collections import deque

def make_digraph(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        if u != v:
            out[u].add(v)
            inn[v].add(u)
    return n, out, inn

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
    if not Q <= sub:
        return False
    if not is_indep(Q, out):
        return False
    np = set(Q)
    for u in Q:
        np |= (out[u] & sub)
    npp = set(np)
    for u in np:
        npp |= (out[u] & sub)
    return npp == sub

def enum_qks(sub, out, inn, cap=5000):
    sub_set = set(sub)
    non_sinks = {v for v in sub_set if out[v] & sub_set}
    sinks = sub_set - non_sinks
    # Group non_sinks into independent twin classes (same in & out within sub_set)
    classes_map = {}
    for v in sorted(non_sinks):
        sig = (frozenset(inn[v] & sub_set), frozenset(out[v] & sub_set))
        classes_map.setdefault(sig, []).append(v)
    classes = list(classes_map.values())
    k = len(classes)
    qks = []
    def dfs(idx, cur, forb):
        if len(qks) >= cap:
            return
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
        # Option 0: pick none from cls
        dfs(idx + 1, cur, forb)
        if v0 not in forb:
            nforb = forb | (out[v0] & non_sinks) | (inn[v0] & non_sinks) | set(cls)
            # Option 1: pick 1 representative (if cls has >1 vertices, only valid if others in cls get 2-dom)
            if len(cls) > 1:
                dfs(idx + 1, cur | {v0}, nforb)
            # Option 2: pick all of cls
            dfs(idx + 1, cur | set(cls), nforb)
    dfs(0, set(), set())
    return qks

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

def eval_all_candidates(n, out, inn, B):
    assert is_source_free(n, out, inn), "Not source-free!"
    assert is_maximal_acyclic(B, n, out, inn), "B not maximal acyclic!"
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

    qU = enum_qks(U, out, inn)
    min_QW = 10**9
    for W in qU:
        R1 = R0 - Nplus(W, out)
        Slost = Rrem - Npp_closed(W | R1, out)
        QW = W | R1 | Slost
        assert is_qk(QW, V, out)
        min_QW = min(min_QW, len(QW))

    qY = enum_qks(Y, out, inn)
    min_Y_H = 10**9
    min_Y_Z_safe = 10**9
    min_Y_Z_rep = 10**9
    for QY0 in qY:
        H = V - Nplus_closed(QY0, out)
        iso_H = {v for v in H if not (inn[v] & H) and not (out[v] & H)}
        H_core = H - iso_H
        for QH_core in enum_qks(H_core, out, inn):
            QH = QH_core | iso_H
            QY = QH | (QY0 - Nplus(QH, out))
            assert is_qk(QY, V, out)
            min_Y_H = min(min_Y_H, len(QY))
        Z = V - Npp_closed(QY0, out)
        iso_Z = {v for v in Z if not (inn[v] & Z) and not (out[v] & Z)}
        Z_core = Z - iso_Z
        for QZ_core in enum_qks(Z_core, out, inn):
            QZ = QZ_core | iso_Z
            if not (Nplus(QZ, out) & QY0):
                QY = QY0 | QZ
                assert is_qk(QY, V, out)
                min_Y_Z_safe = min(min_Y_Z_safe, len(QY))
            QYrep = QZ | (QY0 - Nplus(QZ, out))
            if is_qk(QYrep, V, out):
                min_Y_Z_rep = min(min_Y_Z_rep, len(QYrep))

    YU = Y | U
    qYU = enum_qks(YU, out, inn)
    min_YU_H = 10**9
    min_YU_Z_safe = 10**9
    min_YU_Z_rep = 10**9
    for Q0 in qYU:
        H = V - Nplus_closed(Q0, out)
        iso_H = {v for v in H if not (inn[v] & H) and not (out[v] & H)}
        H_core = H - iso_H
        for QH_core in enum_qks(H_core, out, inn):
            QH = QH_core | iso_H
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
        "n": n, "half": n // 2,
        "|R|": len(R), "|R0|": len(R0), "|S2'|": len(S2p), "|T2|": len(T2),
        "|Y|": len(Y), "|U|": len(U),
        "K1": len(K1), "QW": min_QW,
        "Y_H": min_Y_H, "Y_Z_safe": min_Y_Z_safe, "Y_Z_rep": min_Y_Z_rep,
        "YU_H": min_YU_H, "YU_Z_safe": min_YU_Z_safe, "YU_Z_rep": min_YU_Z_rep,
    }

def build_B1():
    arcs = []
    r, y = 0, 1
    U = [2, 3, 4]
    S2p = list(range(5, 13))
    T2 = list(range(13, 25))
    arcs.append((r, y))
    for u in U:
        arcs.append((y, u))
        arcs.append((u, r))
    arcs += [(2, 3), (3, 4), (4, 2)]
    for s in S2p:
        arcs.append((y, s))
    for i, t in enumerate(T2):
        arcs.append((U[i // 4], t))
    n, out, inn = make_digraph(25, arcs)
    B = {r, y} | set(S2p) | set(T2)
    return n, out, inn, B

print("B1 (n=25):", eval_all_candidates(*build_B1()))

def build_C3_C3_gadget(s_each, t_each):
    # r=0, Y={1,2,3,4} where y0->y1->y2->y0 and y2->y3->y0 (so y3 is a clone of y2 in Y-out-nbrs, and {y3,y0,y1} is acyclic!)
    # Wait: if y3 -> y0 and y2 -> y3, then y1 -> y2 -> y3 -> y0 -> y1!
    # Let's check Q(D[Y]): {y0}, {y1}, {y2}, {y3}? Wait: y3 -> y0 -> y1, misses y2! So {y3, y2}? No, y2 -> y3!
    # Better: y1 -> y3 -> y0 (no arc y2 <-> y3), wait then {y2, y3} is indep.
    # Simplest: Y = {y0, y1, y2, y3} with y0->y1->y2->y0, y1->y3->y0, y2->y3! (No indep pair in Y! Tournament on 4 vertices without source: y0->y1, y1->y2, y2->y0, y1->y3, y2->y3, y3->y0!)
    # Check tournament on 4 vertices: out(y0)={y1}, out(y1)={y2,y3}, out(y2)={y0,y3}, out(y3)={y0}.
    # Every vertex is a QK of D[Y]? y0->y1->{y2,y3} YES; y1->{y2,y3}->y0 YES; y2->{y0,y3}->y1 YES; y3->y0->y1 (misses y2! So y3 is NOT a QK of D[Y]!).
    # And {y3, y0, y1} is acyclic: y3 -> y0 -> y1!
    arcs = []
    r = 0
    Y = [1, 2, 3, 4] # y0, y1, y2, y3
    U = [5, 6, 7]    # u0, u1, u2
    cur = 8
    S_groups = []
    for i in range(3):
        grp = list(range(cur, cur + s_each))
        cur += s_each
        S_groups.append(grp)
    T_groups = []
    for j in range(3):
        grp = list(range(cur, cur + t_each))
        cur += t_each
        T_groups.append(grp)
    n = cur
    for y in Y:
        arcs.append((r, y))
    # D[Y]: tournament on 4 vertices with {y3, y0, y1} acyclic (y3->y0->y1, y3->y1)
    arcs += [(Y[0], Y[1]), (Y[1], Y[2]), (Y[2], Y[0]),
             (Y[3], Y[1]), (Y[2], Y[3]), (Y[3], Y[0])]
    # Y -> U: y0->u0, y1->u2, y2->u1, y3->u1
    arcs += [(Y[0], U[0]), (Y[1], U[2]), (Y[2], U[1]), (Y[3], U[1])]
    arcs += [(U[0], U[1]), (U[1], U[2]), (U[2], U[0])]
    for u in U:
        arcs.append((u, r))
    for i in range(3):
        for s in S_groups[i]:
            arcs.append((Y[i], s))
    for j in range(3):
        for t in T_groups[j]:
            arcs.append((U[j], t))
    n, out, inn = make_digraph(n, arcs)
    B = {r, Y[3], Y[0], Y[1]} | {s for g in S_groups for s in g} | {t for g in T_groups for t in g}
    return n, out, inn, B

print("Y4+C3 (s_each=6, t_each=12, n=62):", eval_all_candidates(*build_C3_C3_gadget(6, 12)))
print("Y4+C3 (s_each=7, t_each=14, n=71):", eval_all_candidates(*build_C3_C3_gadget(7, 14)))

def build_Y4_C3_backarcs(s_each, t_each, t2_to_y=True, add_u_to_y=False):
    arcs = []
    r = 0
    Y = [1, 2, 3, 4]
    U = [5, 6, 7]
    cur = 8
    S_groups = []
    for i in range(3):
        grp = list(range(cur, cur + s_each))
        cur += s_each
        S_groups.append(grp)
    T_groups = []
    for j in range(3):
        grp = list(range(cur, cur + t_each))
        cur += t_each
        T_groups.append(grp)
    n = cur
    for y in Y:
        arcs.append((r, y))
    arcs += [(Y[0], Y[1]), (Y[1], Y[2]), (Y[2], Y[0]),
             (Y[3], Y[1]), (Y[2], Y[3]), (Y[3], Y[0])]
    y_to_u = [(Y[0], U[0]), (Y[1], U[2]), (Y[2], U[1]), (Y[3], U[1])]
    arcs += y_to_u
    if add_u_to_y:
        y_to_u_set = set(y_to_u)
        for y in Y:
            for u in U:
                if (y, u) not in y_to_u_set:
                    arcs.append((u, y))
    arcs += [(U[0], U[1]), (U[1], U[2]), (U[2], U[0])]
    for u in U:
        arcs.append((u, r))
    for i in range(3):
        for s in S_groups[i]:
            arcs.append((Y[i], s))
    for j in range(3):
        for t in T_groups[j]:
            arcs.append((U[j], t))
            if t2_to_y:
                for y in Y:
                    arcs.append((t, y))
    n, out, inn = make_digraph(n, arcs)
    B = {r, Y[3], Y[0], Y[1]} | {s for g in S_groups for s in g} | {t for g in T_groups for t in g}
    return n, out, inn, B

print("Y4+C3 t2_to_y=True:", eval_all_candidates(*build_Y4_C3_backarcs(7, 14, True, False)))
print("Y4+C3 t2_to_y=True, u_to_y=True:", eval_all_candidates(*build_Y4_C3_backarcs(7, 14, True, True)))
