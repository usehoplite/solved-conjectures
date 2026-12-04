#!/usr/bin/env python3
"""Exact integer / Fraction verifier for Lane 80 follow-up:
M-Completion on alpha(D) <= 2, delta^-(D) = 3, and Quasi-Transitive / Cograph WLQK & FSQK.
"""
import random
from fractions import Fraction

def adj_to_sets(adj):
    n = len(adj)
    out = [set(v for v in range(n) if (adj[u] >> v) & 1) for u in range(n)]
    inn = [set(u for u in range(n) if v in out[u]) for v in range(n)]
    return n, out, inn

def is_loopless(n, out):
    return all(u not in out[u] for u in range(n))

def is_oriented(n, out):
    return all(not (v in out[u] and u in out[v]) for u in range(n) for v in range(n))

def is_sc(n, out, inn):
    if n <= 1:
        return True
    def reach(g):
        vis = {0}
        st = [0]
        while st:
            x = st.pop()
            for y in g[x]:
                if y not in vis:
                    vis.add(y)
                    st.append(y)
        return len(vis) == n
    return reach(out) and reach(inn)

def is_alpha_le_2(n, out, inn):
    for u in range(n):
        M = set(range(n)) - {u} - out[u] - inn[u]
        for v in M:
            for w in M:
                if v < w and w not in out[v] and v not in out[w]:
                    return False
    return True

def N1(out, S):
    r = set(S)
    for u in S:
        r |= out[u]
    return r

def N2(out, S):
    r = N1(out, S)
    for u in list(r):
        r |= out[u]
    return r

def is_qk(n, out, Q):
    if any(out[u] & Q for u in Q):
        return False
    return len(N2(out, Q)) == n

def is_mcomp_qk(n, out, inn, Q):
    """Check if Q in M-Completion(D): exists u in Q with Q \\ {u} in Q(D[M(u)])."""
    if not is_qk(n, out, Q):
        return False
    for u in Q:
        M = set(range(n)) - {u} - out[u] - inn[u]
        QM = Q - {u}
        if not (QM <= M):
            continue
        if any((out[x] & QM) for x in QM):
            continue
        r = set(QM)
        for x in QM:
            r |= (out[x] & M)
        for x in list(r):
            r |= (out[x] & M)
        if r >= M:
            return True
    return False

def build_G_any_argmin_d3(k=3, add_w=True):
    """Construct G(k) on n = 3k + 4 + (1 if add_w else 0) vertices:
    0: unique argmin d^- (d^-(0) = 3), B(0) = C_3, M(0) = C_3[T_k], optional w = N^+(0).
    """
    n = 1 + 3 + 3 * k + (1 if add_w else 0)
    out = [set() for _ in range(n)]
    B = [1, 2, 3]
    X = [[4 + i * k + j for j in range(k)] for i in range(3)]
    for i in range(3):
        out[B[i]].add(0)
        out[B[i]].add(B[(i + 1) % 3])
    if add_w:
        w = n - 1
        out[0].add(w)
        for b in B:
            out[b].add(w)
        for grp in X:
            for x in grp:
                out[w].add(x)
    for grp in X:
        for a in range(k):
            for b in range(a + 1, k):
                out[grp[a]].add(grp[b])
    for i in range(3):
        for x in X[i]:
            for y in X[(i + 1) % 3]:
                out[x].add(y)
    for i in range(3):
        for x in X[i]:
            out[x].add(B[i])
            for j in range(3):
                if j != i:
                    out[B[j]].add(x)
    inn = [set(u for u in range(n) if v in out[u]) for v in range(n)]
    return n, out, inn

def verify_canon_4cycles():
    adj12 = [2312, 769, 1538, 3076, 3206, 2332, 809, 1603, 2192, 304, 608, 1216]
    n, out, inn = adj_to_sets(adj12)
    assert n == 12 and is_loopless(n, out) and is_oriented(n, out)
    assert is_sc(n, out, inn) and is_alpha_le_2(n, out, inn)
    assert [u for u in range(n) if len(N2(out, {u})) == n] == []
    for u in range(4):
        nxt = (u + 1) % 4
        M = set(range(n)) - {u} - out[u] - inn[u]
        Bu = inn[u] - N2(out, {u})
        assert Bu == {nxt}
        degs = {v: len(out[v] & M) for v in M}
        maxd = max(degs.values())
        fail_max = [v for v, d in degs.items() if d == maxd and nxt not in N2(out, {v})]
        assert len(fail_max) >= 1
    print("[PASS] Z4_Canon_Tie12 (n=12, ori, SC, king-free, alpha=2): max-out-deg Canonical S_u 4-cycle 0->1->2->3->0.")

    adj20 = [638984, 233473, 405506, 811012, 846470, 644380, 244265, 423235,
             428105, 790915, 598550, 214060, 232464, 399648, 795456, 607872,
             148368, 296496, 531552, 76224]
    n, out, inn = adj_to_sets(adj20)
    assert n == 20 and is_loopless(n, out) and is_oriented(n, out)
    assert is_sc(n, out, inn) and is_alpha_le_2(n, out, inn)
    for u in range(4):
        nxt = (u + 1) % 4
        M = set(range(n)) - {u} - out[u] - inn[u]
        Bu = inn[u] - N2(out, {u})
        assert Bu == {nxt}
        degs = {v: len(out[v] & M) for v in M}
        maxd = max(degs.values())
        max_vs = [v for v, d in degs.items() if d == maxd]
        assert len(max_vs) == 1, f"Expected unique max-deg king at u={u}, got {max_vs}"
        xu = max_vs[0]
        r = {xu} | (out[xu] & M)
        for y in list(r):
            r |= (out[y] & M)
        assert r >= M
        assert nxt not in N2(out, {xu})
        w_scores = {v: Fraction(1 + degs[v], n) for v in M}
        assert all(w_scores[xu] > w_scores[v] for v in M if v != xu)
    print("[PASS] Z4_Canon_Strict20 (n=20, ori, SC, alpha=2): STRICT UNIQUE max-out-deg & uniform-weighted Canonical S_u 4-cycle 0->1->2->3->0.")

    adj10 = [260, 80, 18, 705, 257, 287, 32, 369, 526, 71]
    n, out, inn = adj_to_sets(adj10)
    assert n == 10 and is_loopless(n, out) and is_oriented(n, out) and is_alpha_le_2(n, out, inn)
    msizes = [len(set(range(n)) - {u} - out[u] - inn[u]) for u in range(n)]
    maxM = max(msizes)
    argM = [u for u in range(n) if msizes[u] == maxM]
    for u in argM:
        M = set(range(n)) - {u} - out[u] - inn[u]
        Bu = inn[u] - N2(out, {u})
        assert Bu
        for x in M:
            r = {x} | (out[x] & M)
            for y in list(r):
                r |= (out[y] & M)
            if r >= M:
                assert not (Bu <= N2(out, {x}))
    print(f"[PASS] G10_AllArgmaxM_alpha2 (n=10, ori, alpha=2): ALL argmax |M(u)|={argM} (|M|={maxM}) fail M-Completion.")

def verify_any_argmin_d3():
    for k, add_w, name in [
        (3, True, "G14_AnyArgmin_alpha2_SC_delta3"),
        (3, False, "G13_AnyArgmin_alpha2_delta3"),
        (4, True, "G17_AnyArgmin_alpha2_SC_delta3"),
    ]:
        n, out, inn = build_G_any_argmin_d3(k=k, add_w=add_w)
        assert is_loopless(n, out) and is_oriented(n, out) and is_alpha_le_2(n, out, inn)
        if add_w:
            assert is_sc(n, out, inn)
        indegs = [len(inn[u]) for u in range(n)]
        assert min(indegs) == 3
        argmins = [u for u in range(n) if indegs[u] == 3]
        assert argmins == [0]
        M0 = set(range(n)) - {0} - out[0] - inn[0]
        B0 = inn[0] - N2(out, {0})
        assert B0 == {1, 2, 3}
        kings_M0 = []
        for x in sorted(M0):
            r = {x} | (out[x] & M0)
            for y in list(r):
                r |= (out[y] & M0)
            if r >= M0:
                kings_M0.append(x)
                assert not (B0 <= N2(out, {x}))
        assert len(kings_M0) == 3
        print(f"[PASS] {name} (n={n}, ori, SC={add_w}, alpha=2, delta^-=3): unique argmin d^-=[0] fails M-Completion (0/3 kings cover B(0)).")

def collect_verts(tree):
    if tree[0] == "leaf":
        return [tree[1]]
    elif tree[0] == "union":
        res = []
        for p in tree[1]:
            res.extend(collect_verts(p))
        return res
    else:
        res = []
        for p in tree[2]:
            res.extend(collect_verts(p))
        return res

def solve_tree_wlqk(tree, out, inn, w):
    kind = tree[0]
    if kind == "leaf":
        return {tree[1]}
    elif kind == "union":
        parts = tree[1]
        Q = set()
        for p in parts:
            Q |= solve_tree_wlqk(p, out, inn, w)
        return Q
    elif kind == "blowup":
        S_out, parts = tree[1], tree[2]
        k = len(parts)
        verts = [collect_verts(p) for p in parts]
        W = [sum(w[v] for v in vs) for vs in verts]
        best_i = max(range(k), key=lambda i: (Fraction(1, 2) * W[i] + sum(W[j] for j in S_out[i]), len(S_out[i])))
        return solve_tree_wlqk(parts[best_i], out, inn, w)
    raise ValueError(kind)

def solve_tree_fsqk(tree, out, inn):
    kind = tree[0]
    if kind == "union":
        parts = tree[1]
        dists = [solve_tree_fsqk(p, out, inn) for p in parts]
        cur = [(Fraction(1), set())]
        for d in dists:
            nxt = []
            for p1, q1 in cur:
                for p2, q2 in d:
                    nxt.append((p1 * p2, q1 | q2))
            cur = nxt
        return cur
    elif kind == "blowup":
        S_out, parts = tree[1], tree[2]
        k = len(parts)
        S_in = [set(u for u in range(k) if v in S_out[u]) for v in range(k)]
        sources = [i for i in range(k) if not S_in[i]]
        if sources:
            i0 = sources[0]
            return solve_tree_fsqk(parts[i0], out, inn)
        else:
            i1 = max(range(k), key=lambda i: len(S_out[i]))
            i2 = max(S_in[i1], key=lambda i: len(S_out[i]))
            assert i1 != i2
            w_zero = {v: Fraction(0) for v in collect_verts(tree)}
            Q1 = solve_tree_wlqk(parts[i1], out, inn, w_zero)
            Q2 = solve_tree_wlqk(parts[i2], out, inn, w_zero)
            return [(Fraction(1, 2), Q1), (Fraction(1, 2), Q2)]
    raise ValueError(kind)

def build_digraph_from_tree(tree):
    vs = collect_verts(tree)
    n = len(vs)
    out = [set() for _ in range(n)]
    def fill(t):
        if t[0] == "leaf":
            return [t[1]]
        elif t[0] == "union":
            res = []
            for p in t[1]:
                res.extend(fill(p))
            return res
        else:
            S_out, parts = t[1], t[2]
            pv = [fill(p) for p in parts]
            for i in range(len(parts)):
                for j in S_out[i]:
                    for u in pv[i]:
                        for v in pv[j]:
                            out[u].add(v)
            res = []
            for vs_i in pv:
                res.extend(vs_i)
            return res
    fill(tree)
    inn = [set(u for u in range(n) if v in out[u]) for v in range(n)]
    return n, out, inn

def gen_random_qt_tree(rng, next_id, max_depth, force_sf=False):
    if max_depth == 0 or (not force_sf and rng.random() < 0.35):
        if not force_sf:
            v = next_id[0]; next_id[0] += 1
            return ("leaf", v)
    if rng.random() < 0.25 and max_depth >= 2:
        parts = [gen_random_qt_tree(rng, next_id, max_depth - 1, force_sf=force_sf) for _ in range(2)]
        return ("union", parts)
    k = rng.choice([2, 3, 4])
    S_out = [set() for _ in range(k)]
    if force_sf:
        for i in range(k):
            S_out[i].add((i + 1) % k)
        for i in range(k):
            for j in range(i + 1, k):
                if j in S_out[i] or i in S_out[j]:
                    if rng.random() < 0.25:
                        S_out[i].add(j); S_out[j].add(i)
                else:
                    r = rng.choice([1, 2, 3])
                    if r in (1, 3): S_out[i].add(j)
                    if r in (2, 3): S_out[j].add(i)
    else:
        for i in range(k):
            for j in range(i + 1, k):
                r = rng.choice([1, 2, 3])
                if r in (1, 3): S_out[i].add(j)
                if r in (2, 3): S_out[j].add(i)
    parts = [gen_random_qt_tree(rng, next_id, max_depth - 1, force_sf=False) for _ in range(k)]
    return ("blowup", S_out, parts)

def verify_theorems_target2():
    rng = random.Random(20261204)
    ws_checks = 0
    for _ in range(200):
        n = rng.randint(5, 10)
        out = [set() for _ in range(n)]
        m_sz = rng.randint(1, n - 2)
        M0 = list(range(1, 1 + m_sz))
        P0 = list(range(1 + m_sz, n))
        for v in P0:
            out[0].add(v)
            if rng.random() < 0.4:
                out[v].add(0)
        for i in range(len(M0)):
            for j in range(i + 1, len(M0)):
                r = rng.choice([1, 2, 3])
                if r in (1, 3): out[M0[i]].add(M0[j])
                if r in (2, 3): out[M0[j]].add(M0[i])
        for u in P0:
            for v in P0:
                if u != v and rng.random() < 0.4: out[u].add(v)
            for v in M0:
                if rng.random() < 0.4: out[u].add(v)
                if rng.random() < 0.4: out[v].add(u)
        inn = [set(u for u in range(n) if v in out[u]) for v in range(n)]
        raw_w = [rng.randint(0, 10) for _ in range(n)]
        if sum(raw_w) == 0: raw_w[0] = 1
        tot = sum(raw_w)
        w = [Fraction(x, tot) for x in raw_w]
        x_star = max(M0, key=lambda x: (sum(w[y] for y in ({x} | (out[x] & set(M0)))), len(out[x] & set(M0))))
        Q = {0, x_star}
        assert is_mcomp_qk(n, out, inn, Q)
        cov = sum(w[v] for v in N1(out, Q))
        assert cov >= Fraction(1, 2)
        ws_checks += 1
    print(f"[PASS] Theorem 2.1 (Source/Weak-Source M-Completion Plain WLQK >= 1/2, incl. digons): {ws_checks}/200 exact-Fraction checks.")

    wlqk_checks = 0
    for _ in range(200):
        tree = gen_random_qt_tree(rng, [0], max_depth=3, force_sf=False)
        n, out, inn = build_digraph_from_tree(tree)
        raw_w = [rng.randint(0, 10) for _ in range(n)]
        if sum(raw_w) == 0: raw_w[0] = 1
        tot = sum(raw_w)
        w = {v: Fraction(raw_w[v], tot) for v in range(n)}
        Q = solve_tree_wlqk(tree, out, inn, w)
        assert is_mcomp_qk(n, out, inn, Q)
        assert sum(w[v] for v in N1(out, Q)) >= Fraction(1, 2)
        wlqk_checks += 1

    fsqk_checks = 0
    for _ in range(200):
        tree = gen_random_qt_tree(rng, [0], max_depth=3, force_sf=True)
        n, out, inn = build_digraph_from_tree(tree)
        assert all(len(inn[u]) >= 1 for u in range(n))
        dist = solve_tree_fsqk(tree, out, inn)
        assert sum(p for p, _ in dist) == Fraction(1)
        for p, Q in dist:
            assert p > 0 and is_mcomp_qk(n, out, inn, Q)
        for v in range(n):
            prob_v = sum(p for p, Q in dist if v in Q)
            assert prob_v <= Fraction(1, 2)
        fsqk_checks += 1
    print(f"[PASS] Theorem 2.2 & Cor 2.3 (Semicomplete-Blowup / QT / Cograph M-Completion): {wlqk_checks}/200 WLQK >= 1/2 & {fsqk_checks}/200 FSQK <= 1/2 exact-Fraction checks.")

if __name__ == "__main__":
    verify_canon_4cycles()
    verify_any_argmin_d3()
    verify_theorems_target2()
    print("\nALL EXACT CHECKS PASSED!")
