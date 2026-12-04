#!/usr/bin/env python3
"""
Test whether a 3-fold symmetric chi_vec(D) <= 3 source-free digraph
simultaneously defeats KLS-peeling (both standard and S_lost-repaired Q(W))
on ALL THREE maximized parts B_0, B_1, B_2.
"""
from collections import deque

def is_acyclic(n, adj, subset):
    sub = set(subset)
    indeg = {v: 0 for v in sub}
    for u in sub:
        for v in adj[u]:
            if v in sub:
                indeg[v] += 1
    q = deque([v for v in sub if indeg[v] == 0])
    cnt = 0
    while q:
        u = q.popleft()
        cnt += 1
        for v in adj[u]:
            if v in sub:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return cnt == len(sub)

def unique_acyclic_kernel(n, adj, B):
    sub = set(B)
    indeg = {v: 0 for v in sub}
    for u in sub:
        for v in adj[u]:
            if v in sub:
                indeg[v] += 1
    q = deque([v for v in sub if indeg[v] == 0])
    topo = []
    while q:
        u = q.popleft()
        topo.append(u)
        for v in adj[u]:
            if v in sub:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    assert len(topo) == len(sub), "D[B] is not acyclic!"
    R = set()
    dom = set()
    for v in topo:
        if v not in dom:
            R.add(v)
            dom.add(v)
            for w in adj[v]:
                if w in sub:
                    dom.add(w)
    return R

def all_qks(verts, adj):
    verts = list(verts)
    k = len(verts)
    idx = {v: i for i, v in enumerate(verts)}
    out_mask = [0] * k
    for i, u in enumerate(verts):
        m = 0
        for v in adj[u]:
            if v in idx:
                m |= (1 << idx[v])
        out_mask[i] = m
    full = (1 << k) - 1
    qks = []
    for mask in range(1, 1 << k):
        ok = True
        for i in range(k):
            if (mask >> i) & 1:
                if out_mask[i] & mask:
                    ok = False
                    break
        if not ok:
            continue
        n1 = mask
        for i in range(k):
            if (mask >> i) & 1:
                n1 |= out_mask[i]
        n2 = n1
        for i in range(k):
            if (n1 >> i) & 1:
                n2 |= out_mask[i]
        if n2 == full:
            qks.append({verts[i] for i in range(k) if (mask >> i) & 1})
    return qks

def verify_qk(n, adj, Q):
    Q = set(Q)
    for u in Q:
        for v in adj[u]:
            if v in Q:
                return False, "not independent"
    n1 = set(Q)
    for u in Q:
        n1.update(adj[u])
    n2 = set(n1)
    for u in n1:
        n2.update(adj[u])
    if len(n2) != n:
        return False, f"missed {n - len(n2)} vertices"
    return True, "ok"

def kls_peel_analysis(n, adj, B, label=""):
    assert is_acyclic(n, adj, B), f"{label}: B not acyclic"
    Bset = set(B)
    for v in range(n):
        if v not in Bset:
            if is_acyclic(n, adj, Bset | {v}):
                return {"maximal": False, "can_add": v}
    R = unique_acyclic_kernel(n, adj, Bset)
    Y = set()
    for r in R:
        Y.update(adj[r])
    U = set(range(n)) - R - Y
    R_active = [r for r in R if adj[r]]
    R0 = set(R_active)
    for r in list(R_active):
        cand = R0 - {r}
        cov = set()
        for x in cand:
            cov.update(adj[x])
        if cov == Y:
            R0 = cand

    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)

    S2p = {x for x in (R - R0) if in_adj[x] & Y}
    T2 = {x for x in (R - R0) if not (in_adj[x] & Y)}

    K1 = R0 | T2
    ok1, msg1 = verify_qk(n, adj, K1)
    assert ok1, f"K1 invalid: {msg1}"

    qks_U = all_qks(U, adj)
    best_Q = None
    for W in qks_U:
        n1_W = set(W)
        for w in W:
            n1_W.update(adj[w])
        R1 = R0 - n1_W
        base = W | R1
        n1_b = set(base)
        for x in base:
            n1_b.update(adj[x])
        n2_b = set(n1_b)
        for x in n1_b:
            n2_b.update(adj[x])
        S_lost = (S2p | T2) - n2_b
        QW = base | S_lost
        ok2, msg2 = verify_qk(n, adj, QW)
        assert ok2, f"Q(W) invalid: {msg2}"
        if best_Q is None or len(QW) < len(best_Q):
            best_Q = QW
    return {
        "maximal": True,
        "len_B": len(Bset),
        "len_R": len(R),
        "len_R0": len(R0),
        "len_Y": len(Y),
        "len_U": len(U),
        "len_S2p": len(S2p),
        "len_T2": len(T2),
        "len_K1": len(K1),
        "min_QW": len(best_Q) if best_Q is not None else None,
        "num_U_qks": len(qks_U),
    }

def build_symmetric_3part(xa, xb, xc, s_y):
    """
    3-fold symmetric chi_vec(D) <= 3 source-free digraph.
    For each i in {0,1,2}:
      V_i core = {r_i, y_i, a_i, b_i, c_i} (5 vertices, acyclic)
      plus private sinks: s_y on y_i, xa on a_i, xb on b_i, xc on c_i.
    Total n = 15 + 3*(s_y + xa + xb + xc).
    For part i:
      B_i = V_i U all_sinks (maximal acyclic!)
      R^(i) = {r_i} U all_sinks, R0^(i) = {r_i}
      Y^(i) = {y_i, a_i, b_i, c_i} U {r_j, y_j : j != i}
      U^(i) = {a_j, b_j, c_j : j != i} = TWO DISJOINT C_3's!
    """
    idx = {}
    cur = 0
    for i in range(3):
        for name in ['r', 'y', 'a', 'b', 'c']:
            idx[(name, i)] = cur
            cur += 1
    core_n = cur
    sinks = {}
    counts = {'y': s_y, 'a': xa, 'b': xb, 'c': xc}
    for i in range(3):
        for name in ['y', 'a', 'b', 'c']:
            sinks[(name, i)] = list(range(cur, cur + counts[name]))
            cur += counts[name]
    n = cur
    adj = [set() for _ in range(n)]

    for i in range(3):
        ri = idx[('r', i)]
        yi = idx[('y', i)]
        ai = idx[('a', i)]
        bi = idx[('b', i)]
        ci = idx[('c', i)]
        # Inside V_i: r_i -> y_i, a_i, b_i, c_i; a_i -> b_i (acyclic!)
        adj[ri].update([yi, ai, bi, ci])
        adj[ai].add(bi)
        for name in ['y', 'a', 'b', 'c']:
            u = idx[(name, i)]
            for s in sinks[(name, i)]:
                adj[u].add(s)
        for j in range(3):
            if j == i:
                continue
            rj = idx[('r', j)]
            yj = idx[('y', j)]
            aj = idx[('a', j)]
            bj = idx[('b', j)]
            # r_i -> r_j, y_j (puts r_j, y_j in Y^(i), not U^(i))
            adj[ri].update([rj, yj])
            # y_i -> b_j (ensures b_j cannot be added to B_i, since r_i -> y_i -> b_j -> r_i)
            adj[yi].add(bj)
            # Disjoint C3s in U^(k): a_j -> b_j -> c_i -> a_j
            adj[bj].add(idx[('c', i)])
            adj[idx[('c', i)]].add(aj)
            # Back-arcs U^(i) -> r_i (and y_j -> r_i so y_j cannot be added to B_i)
            adj[yj].add(ri)
            for name in ['a', 'b', 'c']:
                u = idx[(name, j)]
                adj[u].add(ri)

    all_sinks = set(range(core_n, n))
    V_parts = [{idx[(name, i)] for name in ['r', 'y', 'a', 'b', 'c']} for i in range(3)]

    indeg = [0] * n
    for u in range(n):
        for v in adj[u]:
            indeg[v] += 1
    assert all(d >= 1 for d in indeg), f"Has source! min indeg={min(indeg)}"
    for i in range(3):
        assert is_acyclic(n, adj, V_parts[i] | all_sinks), f"V_{i} U sinks not acyclic!"

    print(f"=== Symmetric 3-part chi_vec<=3 (xa={xa}, xb={xb}, xc={xc}, s_y={s_y}, n={n}, floor(n/2)={n//2}) ===")
    all_fail = True
    for i in range(3):
        B_i = V_parts[i] | all_sinks
        res = kls_peel_analysis(n, adj, B_i, f"B_{i}")
        print(f"  Part {i}: {res}")
        if min(res["len_K1"], res["min_QW"]) <= n // 2:
            all_fail = False
    print(f"  ALL THREE PARTS FAIL 3-PART KLS-PEELING? {all_fail}")
    return all_fail

for params in [(26, 26, 13, 17), (22, 24, 11, 16), (20, 22, 10, 15), (18, 20, 9, 14)]:
    build_symmetric_3part(*params)
