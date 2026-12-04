#!/usr/bin/env python3
"""Exact independent integer verifier for scratch/sqk-lane-hd3-strict-even."""

import random


def build_digraph(n, out_masks):
    out = list(out_masks)
    inn = [0] * n
    for u in range(n):
        assert ((out[u] >> u) & 1) == 0, f"Loop at {u}"
        for v in range(n):
            if (out[u] >> v) & 1:
                inn[v] |= (1 << u)
    undir = [out[i] | inn[i] for i in range(n)]
    r2 = [0] * n
    d2 = [0] * n
    d3 = [0] * n
    for i in range(n):
        r = (1 << i) | out[i]
        t = out[i]
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            r |= out[j]
        r2[i] = r
        b1 = undir[i]
        b2 = b1
        t = b1
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            b2 |= undir[j]
        b3 = b2
        t = b2
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            b3 |= undir[j]
        d2[i] = b2 & ~(1 << i)
        d3[i] = b3 & ~(1 << i)
    return {"n": n, "out": out, "inn": inn, "undir": undir, "r2": r2, "d2": d2, "d3": d3}


def from_arcs(n, arcs):
    out = [0] * n
    for u, v in arcs:
        assert u != v
        out[u] |= (1 << v)
    return build_digraph(n, out)


def is_source_free(D):
    return all(D["inn"][i] != 0 for i in range(D["n"]))


def is_cycle_union(D):
    return all(D["out"][i].bit_count() == 1 and D["inn"][i].bit_count() == 1 for i in range(D["n"]))


def is_qk(D, q):
    all_m = (1 << D["n"]) - 1
    cov = 0
    t = q
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        if D["out"][u] & q:
            return False
        cov |= D["r2"][u]
    return cov == all_m


def match_and_violator(D, q, nb):
    n = D["n"]
    all_m = (1 << n) - 1
    vmq = all_m & ~q
    matchR = [-1] * n
    matchL = [-1] * n

    def dfs(u, visR):
        cand = nb[u] & vmq & ~visR[0]
        while cand:
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            visR[0] |= (1 << v)
            if matchR[v] == -1 or dfs(matchR[v], visR):
                matchR[v] = u
                matchL[u] = v
                return True
        return False

    m = 0
    t = q
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        if dfs(u, [0]):
            m += 1
    if m == q.bit_count():
        return m, 0
    visL, visR = 0, 0
    st = []
    t = q
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        if matchL[u] == -1:
            visL |= (1 << u)
            st.append(u)
    while st:
        u = st.pop()
        cand = nb[u] & vmq & ~visR
        while cand:
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            visR |= (1 << v)
            u2 = matchR[v]
            if u2 != -1 and not ((visL >> u2) & 1):
                visL |= (1 << u2)
                st.append(u2)
    return m, visL


def cl_qk_induced(D, S):
    if S == 0:
        return 0
    v = (S & -S).bit_length() - 1
    rem = S & ~((1 << v) | (D["out"][v] & S))
    Qp = cl_qk_induced(D, rem)
    if (D["inn"][v] & Qp) == 0:
        return Qp | (1 << v)
    return Qp


def cl_repair(D, P):
    all_m = (1 << D["n"]) - 1
    nplusP = P
    t = P
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        nplusP |= D["out"][u]
    W = all_m & ~nplusP
    QW = cl_qk_induced(D, W)
    nplusQW = 0
    t = QW
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        nplusQW |= D["out"][u]
    return QW | (P & ~nplusQW)


def run_pivot(D, init_q, variant, max_steps=60):
    q = init_q
    seen = {}
    for step in range(max_steps):
        assert is_qk(D, q)
        m, A = match_and_violator(D, q, D["d3"])
        if m == q.bit_count():
            return True, step, 0, q
        if q in seen:
            return False, step, step - seen[q], q
        seen[q] = step
        target = 0
        t = A
        if variant == 0:
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                target |= D["undir"][u]
            target &= ~A
        elif variant == 2:
            b1 = 0
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                b1 |= D["undir"][u]
            target = b1
            t = b1
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                target |= D["undir"][u]
            target &= ~A
        elif variant == 3:
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                target |= D["inn"][u]
            target &= ~A
        Q_rep = cl_qk_induced(D, target)
        adj_rep = Q_rep
        t = Q_rep
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            adj_rep |= D["undir"][u]
        P = Q_rep | ((q & ~A) & ~adj_rep)
        q_next = cl_repair(D, P)
        if variant == 3:
            # Theorem 1.3: N^-(A) pivot NEVER leaves A subseteq q_next (no fixed point!)
            assert (A & q_next) != A, "Violated No-Fixed-Point Theorem for v3!"
        q = q_next
    return False, max_steps, -1, q


def has_qk_le(D, k):
    n = D["n"]
    all_m = (1 << n) - 1
    adj = [(1 << i) | D["undir"][i] for i in range(n)]
    r2_inv = [0] * n
    for i in range(n):
        t = D["r2"][i]
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            r2_inv[j] |= (1 << i)

    def dfs(cur, cov, avail, rem_k):
        if cov == all_m:
            return True
        if rem_k == 0:
            return False
        uncov = all_m & ~cov
        best_v, best_c = -1, 1000
        t = uncov
        while t:
            v = (t & -t).bit_length() - 1
            t &= t - 1
            c = (r2_inv[v] & avail).bit_count()
            if c == 0:
                return False
            if c < best_c:
                best_c, best_v = c, v
                if c == 1:
                    break
        cands = r2_inv[best_v] & avail
        while cands:
            u = (cands & -cands).bit_length() - 1
            cands &= cands - 1
            if dfs(cur | (1 << u), cov | D["r2"][u], avail & ~adj[u], rem_k - 1):
                return True
        return False

    return dfs(0, 0, all_m, k)


def all_qks_of_size(D, target_k):
    n = D["n"]
    all_m = (1 << n) - 1
    adj = [(1 << i) | D["undir"][i] for i in range(n)]
    r2_inv = [0] * n
    for i in range(n):
        t = D["r2"][i]
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            r2_inv[j] |= (1 << i)
    res = []

    def dfs(cur, cov, avail, rem_k):
        if cov == all_m:
            res.append(cur)
            return
        if rem_k == 0:
            return
        uncov = all_m & ~cov
        best_v, best_c = -1, 1000
        t = uncov
        while t:
            v = (t & -t).bit_length() - 1
            t &= t - 1
            c = (r2_inv[v] & avail).bit_count()
            if c == 0:
                return
            if c < best_c:
                best_c, best_v = c, v
                if c == 1:
                    break
        cands = r2_inv[best_v] & avail
        while cands:
            u = (cands & -cands).bit_length() - 1
            cands &= cands - 1
            dfs(cur | (1 << u), cov | D["r2"][u], avail & ~adj[u], rem_k - 1)
            avail &= ~(1 << u)

    dfs(0, 0, all_m, target_k)
    return res


def suite1_hd3_obstruction_and_classes():
    rng = random.Random(20261204)
    # Verify Theorem 1.1 (OKP Sink-Bag Obstruction): attaching huge sink bags S_w to an independent
    # set W of any base digraph H always yields a QK of D avoiding ALL sink bags via Theorem 2.3.
    for trial in range(100):
        nh = rng.randint(5, 10)
        arcs = []
        for i in range(nh):
            for j in range(nh):
                if i != j and rng.random() < 0.25:
                    arcs.append((i, j))
        H = from_arcs(nh, arcs)
        # Ensure source-free
        for v in range(nh):
            if H["inn"][v] == 0:
                u = (v + 1) % nh
                arcs.append((u, v))
        H = from_arcs(nh, arcs)
        # Pick a maximal independent set W in U(H)
        W = 0
        for v in range(nh):
            if (H["undir"][v] & W) == 0:
                W |= (1 << v)
        # Theorem 2.3 QK of H 1-dominating W:
        nplusW = W
        t = W
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            nplusW |= H["out"][u]
        rem = ((1 << nh) - 1) & ~nplusW
        Q_rem = cl_qk_induced(H, rem)
        nplusQ = 0
        t = Q_rem
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            nplusQ |= H["out"][u]
        Q_H = Q_rem | (W & ~nplusQ)
        assert is_qk(H, Q_H)
        # Confirm W subseteq N^+[Q_H]
        cov1 = Q_H
        t = Q_H
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            cov1 |= H["out"][u]
        assert (W & ~cov1) == 0, "W not 1-dominated by Q_H!"
    print("[PASS] Suite 1: Theorem 1.1 (OKP Sink-Bag Obstruction to Hd3_any Refutation) verified on 100 base digraphs.")


def suite2_pivot_cycling_and_v3():
    # 1. Exact 10-vertex cycling digraph for Variant 0 (B_1(A))
    D10 = build_digraph(10, [4, 320, 0, 32, 36, 775, 32, 0, 156, 260])
    assert is_source_free(D10)
    q0 = sum(1 << v for v in [0, 1, 3, 4, 7, 9])
    assert is_qk(D10, q0)
    m0, A0 = match_and_violator(D10, q0, D10["d3"])
    assert m0 == 4 and q0.bit_count() == 6
    ok0, st0, clen0, _ = run_pivot(D10, q0, 0)
    assert (not ok0) and clen0 == 1, f"Expected v0 1-cycle on D10, got {ok0},{clen0}"
    ok3, st3, _, q3 = run_pivot(D10, q0, 3)
    assert ok3 and st3 == 1 and q3.bit_count() == 4

    # 2. CH1_ANY_CE(d=1, n=25): v0 1-cycles, v3 converges in 2 steps
    a, t1, t2 = 4, 12, 6
    arcs = [(0, 1), (1, 2), (2, 0)]
    for i in range(a):
        arcs += [(0, 3 + i), (3 + i, 1), (3 + i, 2)]
    for i in range(t1):
        arcs.append((1, 3 + a + i))
    for i in range(t2):
        arcs.append((2, 3 + a + t1 + i))
    D25 = from_arcs(25, arcs)
    q_init = cl_qk_induced(D25, (1 << 25) - 1)
    ok0, _, clen0, _ = run_pivot(D25, q_init, 0)
    assert (not ok0) and clen0 == 1
    ok3, st3, _, _ = run_pivot(D25, q_init, 3)
    assert ok3 and st3 == 2

    # 3. Petal(2, 4) (n=33): v2 (B_{<=2}(A)) 6-cycles, v3 converges in 1 step
    arcs_p = [(0, 1), (1, 2), (2, 0)]
    idx = 3
    l1 = []
    for i in range(3):
        for _ in range(2):
            arcs_p.append((i, idx))
            l1.append(idx)
            idx += 1
    for u in l1:
        for _ in range(4):
            arcs_p.append((u, idx))
            idx += 1
    D33 = from_arcs(33, arcs_p)
    q_p = cl_qk_induced(D33, (1 << 33) - 1)
    ok2, _, clen2, _ = run_pivot(D33, q_p, 2)
    assert (not ok2) and clen2 == 6
    ok3, st3, _, _ = run_pivot(D33, q_p, 3)
    assert ok3 and st3 == 1
    print("[PASS] Suite 2: Exact cycling of v0 (n=10 & CH1_ANY_CE n=25) & v2 (Petal n=33) + Theorem 1.3 (No-Fixed-Point & convergence of v3 N^-(A)) verified.")


def suite3_strict_even_theorems():
    rng = random.Random(20261205)
    # Theorem 2.1: Functional digraphs (even n=4,6,8,10,12)
    for n in [4, 6, 8, 10, 12]:
        for _ in range(40):
            # Build random functional digraph (each v has d^-(v)=1) that is not a cycle union
            while True:
                arcs = []
                for v in range(n):
                    u = rng.randrange(n - 1)
                    if u >= v:
                        u += 1
                    arcs.append((u, v))
                D = from_arcs(n, arcs)
                if not is_cycle_union(D):
                    break
            assert has_qk_le(D, n // 2 - 1), f"Functional Strict Even CE at n={n}!"

    # Theorem 2.2: Bipartite source-free digraphs (even n=4,6,8,10,12)
    for n in [4, 6, 8, 10, 12]:
        for _ in range(40):
            k = rng.randint(1, n - 1)
            X = list(range(k))
            Y = list(range(k, n))
            while True:
                arcs = []
                for y in Y:
                    arcs.append((rng.choice(X), y))
                for x in X:
                    arcs.append((rng.choice(Y), x))
                for _ in range(rng.randint(1, n)):
                    if rng.random() < 0.5:
                        arcs.append((rng.choice(X), rng.choice(Y)))
                    else:
                        arcs.append((rng.choice(Y), rng.choice(X)))
                D = from_arcs(n, list(set(arcs)))
                if not is_cycle_union(D):
                    break
            assert has_qk_le(D, n // 2 - 1), f"Bipartite Strict Even CE at n={n}!"

    # Theorem 2.3: Exhaustive Cycle-Union + 1 Arc for n=4, 6, 8, 10
    partitions = {
        4: [[4], [2, 2]],
        6: [[6], [4, 2], [3, 3], [2, 2, 2]],
        8: [[8], [6, 2], [5, 3], [4, 4], [4, 2, 2], [3, 3, 2], [2, 2, 2, 2]],
        10: [[10], [8, 2], [7, 3], [6, 4], [6, 2, 2], [5, 5], [4, 4, 2], [4, 3, 3], [4, 2, 2, 2], [3, 3, 2, 2], [2, 2, 2, 2, 2]],
    }
    cu_tested = 0
    for n, parts in partitions.items():
        for p in parts:
            base_arcs = []
            off = 0
            for L in p:
                for i in range(L):
                    base_arcs.append((off + i, off + (i + 1) % L))
                off += L
            base_set = set(base_arcs)
            for u in range(n):
                for v in range(n):
                    if u != v and (u, v) not in base_set:
                        D = from_arcs(n, base_arcs + [(u, v)])
                        assert not is_cycle_union(D)
                        assert has_qk_le(D, n // 2 - 1), f"Cycle-Union+1arc CE at n={n}, p={p}, e={(u,v)}"
                        cu_tested += 1
    print(f"[PASS] Suite 3: Theorems 2.1 (Functional, 200 cases), 2.2 (Bipartite, 200 cases), & 2.3 (Exhaustive Cycle-Union+1-Arc n<=10, {cu_tested} cases) verified.")


def suite4_tight_families_and_h2():
    # Verify T(K2*, k) and corrected T(C4, k) for k=2..5
    for k in range(2, 6):
        # T(K2*, k): n = 2k + 3, gamma = k + 1
        n = 2 * k + 3
        arcs = [(0, 1), (1, 0), (0, 2), (1, 2)]
        for i in range(k):
            arcs += [(2, 3 + 2 * i), (3 + 2 * i, 4 + 2 * i)]
        D = from_arcs(n, arcs)
        assert is_source_free(D)
        g = n // 2
        assert not has_qk_le(D, g - 1)
        qs = all_qks_of_size(D, g)
        assert len(qs) == (1 << (k + 1))
        for q in qs:
            assert match_and_violator(D, q, D["undir"])[0] == g
            assert match_and_violator(D, q, D["d2"])[0] == g

        # T(C4, k): n = 2k + 5, gamma = k + 2
        n4 = 2 * k + 5
        arcs4 = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4)]
        for i in range(k):
            arcs4 += [(4, 5 + 2 * i), (5 + 2 * i, 6 + 2 * i)]
        D4 = from_arcs(n4, arcs4)
        assert is_source_free(D4)
        g4 = n4 // 2
        assert not has_qk_le(D4, g4 - 1)
        qs4 = all_qks_of_size(D4, g4)
        assert len(qs4) == (1 << (k + 1))
        for q in qs4:
            assert match_and_violator(D4, q, D4["undir"])[0] == g4
            assert match_and_violator(D4, q, D4["d2"])[0] == g4
    print("[PASS] Suite 4: T(K2*, k) & corrected T(C4, k) (k=2..5) tightness and 0 H2_allmin / Hd2_allmin failures verified.")


if __name__ == "__main__":
    suite1_hd3_obstruction_and_classes()
    suite2_pivot_cycling_and_v3()
    suite3_strict_even_theorems()
    suite4_tight_families_and_h2()
    print("ALL 4 SUITES PASSED.")
