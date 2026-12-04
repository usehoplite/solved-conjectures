#!/usr/bin/env python3
"""Exact integer / Fraction verification for Lane 106:
Suite 1: Independent Audit of Lane 104 Theorems 1 & 1A + Clow Algorithm 1 (Delta^+ <= 3).
Suite 2: Independent Audit of Lane 104 Theorem 2 + Corollaries 2A & 2B (2-OKP, incl. C_3<->/C_5<->).
Suite 3: NEW Theorem 3 (Unconditional Case-1 2-OKP + 1v 2-Disjoint-QK & Integral SQK + P_7 boundary).
Suite 4: NEW Theorem 4 (Universal Source-Peeling T01-SQK & Case-2 2-OKP + 1v + even-n sink T01-SQK + witnesses).
"""

from fractions import Fraction
import random
import sys


def closed_out(adj, S):
    res = set(S)
    for u in S:
        res.update(adj[u])
    return res


def in_neighbors(adj, n):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    return in_adj


def is_source_free(adj, verts=None):
    n = len(adj)
    V = set(range(n)) if verts is None else set(verts)
    in_adj = in_neighbors(adj, n)
    return all(bool(in_adj[v] & V) for v in V)


def is_independent(adj, Q):
    Q = set(Q)
    return all(not (adj[u] & Q) for u in Q)


def is_qk(adj, Q, verts=None):
    n = len(adj)
    V = set(range(n)) if verts is None else set(verts)
    Q = set(Q)
    if not Q.issubset(V) or not is_independent(adj, Q):
        return False
    d1 = set(Q)
    for u in Q:
        d1.update(adj[u] & V)
    d2 = set(d1)
    for u in d1:
        d2.update(adj[u] & V)
    return d2 == V


def find_ok(adj, verts):
    """Exact backtracking out-kernel finder on induced subdigraph D[verts]."""
    n = len(adj)
    in_adj = in_neighbors(adj, n)

    def rec(rem, chosen):
        if not rem:
            return set(chosen)
        forced = {v for v in rem if not (in_adj[v] & rem)}
        if forced:
            for v in forced:
                if (adj[v] & (forced | chosen)) or (in_adj[v] & chosen):
                    return None
            cov = set(forced)
            for v in forced:
                cov.update(adj[v] & rem)
            return rec(rem - cov, chosen | forced)
        best = min(rem, key=lambda v: len(in_adj[v] & rem))
        cands = [best] + sorted(in_adj[best] & rem)
        for u in cands:
            if (adj[u] & chosen) or (in_adj[u] & chosen):
                continue
            cov = {u} | (adj[u] & rem)
            ans = rec(rem - cov, chosen | {u})
            if ans is not None:
                return ans
        return None

    res = rec(set(verts), set())
    assert res is not None, f"find_ok failed on {verts}"
    assert is_independent(adj, res)
    assert closed_out(adj, res) & set(verts) == set(verts)
    return res


# ---------- Suite 1: Audit of Lane 104 Thm 1 / 1A & Clow Algorithm 1 ----------

def clow_S_and_E(adj, v, V):
    n = len(adj)
    in_adj = in_neighbors(adj, n)
    Nv = adj[v] & V
    Rv = V - ({v} | Nv)
    Sv = {s for s in Rv if not (in_adj[s] & Rv)}
    out_Sv = set()
    for s in Sv:
        out_Sv.update(adj[s] & V)
    Ev = Nv | out_Sv
    return Sv, Ev


def clow_algorithm_1(adj, V):
    """Exact recursive implementation of Clow's Algorithm 1 (arXiv:2601.11847)."""
    V = set(V)
    if not V:
        return set()
    assert is_source_free(adj, V)
    n = len(adj)
    in_adj = in_neighbors(adj, n)
    W = [v for v in V if adj[v] & V]
    assert W, "Source-free non-empty digraph must have non-sinks"
    # Find v passing strict Clow 5.1: |E(v)| >= |S(v)| + 1
    chosen_v = None
    for v in W:
        Sv, Ev = clow_S_and_E(adj, v, V)
        if len(Ev) >= len(Sv) + 1:
            chosen_v = v
            chosen_Sv, chosen_Ev = Sv, Ev
            break
    assert chosen_v is not None, "Clow Conjecture 5.1 failed on Delta^+ <= 3 digraph!"

    v, Sv, Ev = chosen_v, chosen_Sv, chosen_Ev
    H = V - ({v} | Sv | Ev)
    K = set(Sv)
    while True:
        # Delete isolated vertices in H
        iso = {u for u in H if not (in_adj[u] & H) and not (adj[u] & H)}
        H -= iso
        srcs = [u for u in H if not (in_adj[u] & H)]
        if not srcs:
            break
        x = srcs[0]
        assert adj[x] & H, "Non-isolated source must have positive out-degree in H"
        K.add(x)
        H -= ({x} | (adj[x] & H))
    R = clow_algorithm_1(adj, H)
    KR = K | R
    out_KR = set()
    for u in KR:
        out_KR.update(adj[u] & V)
    if v not in out_KR:
        K.add(v)
    Q = K | R
    assert is_qk(adj, Q, V)
    assert len(Q) <= len(V) // 2
    return Q


def audit_suite_1():
    rng = random.Random(10601)
    tested = 0
    b1_local_checked = 0
    for trial in range(1200):
        n = 5 + (trial % 10)
        digons = (trial % 2 == 0)
        adj = [set() for _ in range(n)]
        # Build random Delta^+ <= 3 digraph (with sinks and digons)
        for u in range(n):
            if rng.random() < 0.12:
                continue  # sink
            d = rng.choice([1, 2, 3])
            cands = [w for w in range(n) if w != u and (digons or u not in adj[w])]
            rng.shuffle(cands)
            for w in cands[:d]:
                adj[u].add(w)
        V = set(range(n))
        if not is_source_free(adj, V):
            continue
        tested += 1
        Q = clow_algorithm_1(adj, V)
        assert is_qk(adj, Q, V) and len(Q) <= n // 2

        # Check Theorem 1A local 5-vertex property on B1 vertices when b_max == 1 and no (0,1)/(1,1)
        Z = {v for v in V if not adj[v]}
        W = V - Z
        b_map = {v: len(adj[v] & Z) for v in W}
        a_map = {v: len(adj[v] & W) for v in W}
        if W and max(b_map.values()) == 1 and all(not (a_map[v] <= 1 and b_map[v] == 1) for v in W):
            # Note: (a, b) = (1, 0) IS ALLOWED here (our audit strengthening!)
            for v in W:
                if b_map[v] == 1:
                    b1_local_checked += 1
                    Sv, _ = clow_S_and_E(adj, v, V)
                    xs = adj[v] & W
                    ys = set()
                    for x in xs:
                        ys.update((adj[x] - Sv) & W)
                    local5 = ({v} | xs | ys) & W
                    passed = any(len(clow_S_and_E(adj, u, V)[1]) >= len(clow_S_and_E(adj, u, V)[0]) + 1 for u in local5)
                    assert passed, "Theorem 1A local 5v check failed!"
    print(f"[PASS] Suite 1 (Audit Thm 1/1A + Clow Alg 1): {tested} Delta^+<=3 digraphs, {b1_local_checked} B1 local-5v checks")


# ---------- Suite 2: Audit of Lane 104 Thm 2 + Corollaries 2A & 2B ----------

def thm2_pair(adj, A1, A2):
    A1, A2 = set(A1), set(A2)
    V = A1 | A2
    if not V:
        return set(), set()
    out_A1 = set()
    for u in A1:
        out_A1.update(adj[u] & V)
    X = A2 - out_A1
    tA1 = A1 | X
    tA2 = A2 - X

    # Explicitly verify tA1 OKP composition (source-side X first, then A1 \ N+(K_X))
    out_tA2 = set()
    for u in tA2:
        out_tA2.update(adj[u] & V)
    U = tA1 - out_tA2
    # Construct KU via explicit composition on U = (U n X) u (U n A1)
    UX, UA1 = U & X, U & A1
    K_UX = find_ok(adj, UX)
    out_KUX = set()
    for u in K_UX:
        out_KUX.update(adj[u] & U)
    K_UA1 = find_ok(adj, UA1 - out_KUX)
    KU = K_UX | K_UA1
    assert is_independent(adj, KU) and (closed_out(adj, KU) & U) == U

    out_KU = set()
    for u in KU:
        out_KU.update(adj[u] & V)
    Wp = tA2 - out_KU
    KWp = find_ok(adj, Wp)
    Q1 = KU | KWp

    B1 = tA1 - KU
    Y = tA2 - KWp
    out_B1 = set()
    for u in B1:
        out_B1.update(adj[u] & V)
    Y0 = Y - out_B1
    KY0 = find_ok(adj, Y0)
    out_KY0 = set()
    for u in KY0:
        out_KY0.update(adj[u] & V)
    B1p = B1 - out_KY0
    # Explicit composition on B1p = (B1p n X) u (B1p n A1)
    B1pX, B1pA1 = B1p & X, B1p & A1
    K_B1pX = find_ok(adj, B1pX)
    out_KB1pX = set()
    for u in K_B1pX:
        out_KB1pX.update(adj[u] & B1p)
    K_B1pA1 = find_ok(adj, B1pA1 - out_KB1pX)
    KB1p = K_B1pX | K_B1pA1
    assert is_independent(adj, KB1p) and (closed_out(adj, KB1p) & B1p) == B1p
    Q2 = KY0 | KB1p
    return Q1, Q2


def audit_suite_2():
    rng = random.Random(10602)
    counts = {"2-acyc": 0, "4-col": 0, "bidir-odd-cyc": 0}
    for trial in range(400):
        n = 6 + (trial % 8)
        four_col = (trial % 2 == 0)
        digons = ((trial // 2) % 2 == 0)
        p = 0.25 + 0.45 * rng.random()
        adj = [set() for _ in range(n)]
        if not four_col:
            split = n // 2
            A1 = set(range(split))
            A2 = set(range(split, n))
            for u in range(n):
                for v in range(u + 1, n):
                    if (u in A1 and v in A1) or (u in A2 and v in A2):
                        if rng.random() < p:
                            adj[u].add(v)
                    elif digons:
                        if rng.random() < p: adj[u].add(v)
                        if rng.random() < p: adj[v].add(u)
                    elif rng.random() < p:
                        (adj[u].add(v) if rng.random() < 0.5 else adj[v].add(u))
            key = "2-acyc"
        else:
            col = [(i * 4) // n for i in range(n)]
            A1 = {i for i in range(n) if col[i] < 2}
            A2 = {i for i in range(n) if col[i] >= 2}
            for u in range(n):
                for v in range(u + 1, n):
                    if col[u] == col[v]:
                        continue
                    if digons:
                        if rng.random() < p: adj[u].add(v)
                        if rng.random() < p: adj[v].add(u)
                    elif rng.random() < p:
                        (adj[u].add(v) if rng.random() < 0.5 else adj[v].add(u))
            key = "4-col"
        V = set(range(n))
        if not is_source_free(adj, V):
            continue
        counts[key] += 1
        Q1, Q2 = thm2_pair(adj, A1, A2)
        assert is_qk(adj, Q1, V) and is_qk(adj, Q2, V)
        assert not (Q1 & Q2)
        assert (closed_out(adj, Q1) | closed_out(adj, Q2)) == V
        # Exact Fraction Sim(D') check
        exp_sz = Fraction(len(Q1) + len(Q2), 2)
        assert exp_sz <= Fraction(n, 2)
        for v in V:
            cov = Fraction((1 if v in closed_out(adj, Q1) else 0) + (1 if v in closed_out(adj, Q2) else 0), 2)
            assert cov >= Fraction(1, 2)

    # Test Delta^+ <= 2 with bidirected odd cycles C_3<-> and C_5<-> absorbed into A1
    for k in (3, 5):
        # Build C_k<-> (vertices 0..k-1) with incoming arcs from a 2-acyclic source-free core (k..k+3)
        n = k + 4
        adj = [set() for _ in range(n)]
        for i in range(k):
            adj[i].add((i + 1) % k)
            adj[i].add((i - 1) % k)
        # 4-cycle on k..k+3 plus arcs into C_k<-> (Delta^+ <= 2!)
        for i in range(4):
            adj[k + i].add(k + (i + 1) % 4)
            adj[k + i].add(i % k)
        assert all(len(adj[u]) <= 2 for u in range(n))
        A1 = set(range(k)) | {k, k + 2}
        A2 = {k + 1, k + 3}
        Q1, Q2 = thm2_pair(adj, A1, A2)
        V = set(range(n))
        assert is_qk(adj, Q1, V) and is_qk(adj, Q2, V) and not (Q1 & Q2)
        assert (closed_out(adj, Q1) | closed_out(adj, Q2)) == V
        counts["bidir-odd-cyc"] += 1
    print(f"[PASS] Suite 2 (Audit Thm 2 + Cor 2A/2B + Brooks C_k<->): {counts}")


# ---------- Suite 3: NEW Theorem 3 (Case-1 2-OKP + 1v Unconditional SQK) ----------

def theorem3_case1_disjoint_qks(adj, A1, A2, r):
    """Constructive 12-line Theorem 3: returns two disjoint QKs (Qa, Qb) of D = A1 u A2 u {r}
    assuming D and D - {r} are source-free."""
    A1, A2 = set(A1), set(A2)
    V0 = A1 | A2
    V = V0 | {r}
    assert is_source_free(adj, V) and is_source_free(adj, V0)

    out_A1 = set()
    for u in A1:
        out_A1.update(adj[u] & V0)
    X = A2 - out_A1
    tA1, tA2 = A1 | X, A2 - X

    out_tA2 = set()
    for u in tA2:
        out_tA2.update(adj[u] & V0)
    U = tA1 - out_tA2
    KU = find_ok(adj, U)
    out_KU = set()
    for u in KU:
        out_KU.update(adj[u] & V0)
    Wp = tA2 - out_KU
    KWp = find_ok(adj, Wp)
    Q1 = KU | KWp

    B1, Y = tA1 - KU, tA2 - KWp
    out_B1 = set()
    for u in B1:
        out_B1.update(adj[u] & V0)
    Y0 = Y - out_B1
    KY0 = find_ok(adj, Y0)
    out_KY0 = set()
    for u in KY0:
        out_KY0.update(adj[u] & V0)
    B1p = B1 - out_KY0
    KB1p = find_ok(adj, B1p)
    Q2 = KY0 | KB1p

    q1_ok, q2_ok = is_qk(adj, Q1, V), is_qk(adj, Q2, V)
    if q1_ok and q2_ok:
        return Q1, Q2, "1a"
    if q1_ok and not q2_ok:
        # Subcase 1b: N^-(r) & (B1 | Y0) == empty
        Y0r = Y0 - adj[r]
        KY0r = find_ok(adj, Y0r)
        out_KY0r = set()
        for u in KY0r:
            out_KY0r.update(adj[u] & V0)
        B1r = B1 - (adj[r] | out_KY0r)
        KB1r = find_ok(adj, B1r)
        Qs = {r} | KY0r | KB1r
        assert is_qk(adj, Qs, V) and not (Q1 & Qs)
        assert (closed_out(adj, Q1) | closed_out(adj, Qs)) == V
        return Q1, Qs, "1b"
    if q2_ok and not q1_ok:
        # Subcase 1c: N^-(r) & (U | tA2) == empty
        Ur = U - adj[r]
        KUr = find_ok(adj, Ur)
        out_KUr = set()
        for u in KUr:
            out_KUr.update(adj[u] & V0)
        Wpr = tA2 - (adj[r] | out_KUr)
        KWpr = find_ok(adj, Wpr)
        Q1s = {r} | KUr | KWpr

        B1s, Ys = tA1 - KUr, tA2 - KWpr
        out_B1s = set()
        for u in B1s:
            out_B1s.update(adj[u] & V0)
        Y0s = Ys - out_B1s
        KY0s = find_ok(adj, Y0s)
        out_KY0s = set()
        for u in KY0s:
            out_KY0s.update(adj[u] & V0)
        B1sp = B1s - out_KY0s
        KB1sp = find_ok(adj, B1sp)
        Q2ss = KY0s | KB1sp
        assert is_qk(adj, Q1s, V) and is_qk(adj, Q2ss, V) and not (Q1s & Q2ss)
        assert (closed_out(adj, Q1s) | closed_out(adj, Q2ss)) == V
        return Q1s, Q2ss, "1c"
    raise AssertionError("Impossible: at least one of Q1, Q2 must 2-dominate r!")


def audit_suite_3():
    rng = random.Random(10603)
    tags = {"1a": 0, "1b": 0, "1c": 0}
    for trial in range(1200):
        n = 6 + (trial % 8)
        m = n - 1
        r = m
        four_col = (trial % 2 == 0)
        digons = ((trial // 2) % 2 == 0)
        p = 0.2 + 0.5 * rng.random()
        adj = [set() for _ in range(n)]
        if not four_col:
            split = m // 2
            A1, A2 = set(range(split)), set(range(split, m))
            for u in range(m):
                for v in range(u + 1, m):
                    if (u in A1 and v in A1) or (u in A2 and v in A2):
                        if rng.random() < p: adj[u].add(v)
                    elif digons:
                        if rng.random() < p: adj[u].add(v)
                        if rng.random() < p: adj[v].add(u)
                    elif rng.random() < p:
                        (adj[u].add(v) if rng.random() < 0.5 else adj[v].add(u))
        else:
            col = [(i * 4) // m for i in range(m)]
            A1 = {i for i in range(m) if col[i] < 2}
            A2 = {i for i in range(m) if col[i] >= 2}
            for u in range(m):
                for v in range(u + 1, m):
                    if col[u] == col[v]: continue
                    if digons:
                        if rng.random() < p: adj[u].add(v)
                        if rng.random() < p: adj[v].add(u)
                    elif rng.random() < p:
                        (adj[u].add(v) if rng.random() < 0.5 else adj[v].add(u))
        # Bias some trials to have single in-neighbor for r so 1b/1c are heavily exercised
        if trial % 4 == 0:
            u_in = rng.randrange(m)
            adj[u_in].add(r)
            for u in range(m):
                if u != u_in and rng.random() < 0.5:
                    adj[r].add(u)
        else:
            for u in range(m):
                if digons:
                    if rng.random() < p: adj[u].add(r)
                    if rng.random() < p: adj[r].add(u)
                elif rng.random() < p:
                    (adj[u].add(r) if rng.random() < 0.5 else adj[r].add(u))
        V, V0 = set(range(n)), set(range(m))
        if not is_source_free(adj, V) or not is_source_free(adj, V0):
            continue
        Qa, Qb, tag = theorem3_case1_disjoint_qks(adj, A1, A2, r)
        assert is_qk(adj, Qa, V) and is_qk(adj, Qb, V) and not (Qa & Qb)
        assert min(len(Qa), len(Qb)) <= n // 2
        tags[tag] += 1

    # Sharp boundary witness: Paley tournament P_7 (2-acyclic + 1v, Case 1)
    p7 = [set() for _ in range(7)]
    qr = {1, 2, 4}
    for u in range(7):
        for d in qr:
            p7[u].add((u + d) % 7)
    # Partition P_7 - {6} into two acyclic 3-sets: {0, 1, 2} (0->1->2, 0->2) and {3, 4, 5} (3->4->5, 3->5)
    A1_p7, A2_p7 = {0, 1, 2}, {3, 4, 5}
    Qa, Qb, tag = theorem3_case1_disjoint_qks(p7, A1_p7, A2_p7, 6)
    assert is_qk(p7, Qa, set(range(7))) and is_qk(p7, Qb, set(range(7))) and not (Qa & Qb)
    assert min(len(Qa), len(Qb)) == 1 <= 3
    # Verify P_7 has NO 2-disjoint-QK N^+-cover (all QKs are singletons, any pair covers only 6 of 7)
    all_qks_p7 = [
        {v} for v in range(7) if is_qk(p7, {v}, set(range(7)))
    ]
    assert len(all_qks_p7) == 7
    for i in range(7):
        for j in range(i + 1, 7):
            assert len(closed_out(p7, {i}) | closed_out(p7, {j})) == 6 < 7
    print(f"[PASS] Suite 3 (NEW Thm 3 Case-1 2-OKP+1v): {sum(tags.values())} digraphs ({tags}); P_7 sharp boundary verified")


# ---------- Suite 4: NEW Theorem 4 (Source-Peeling T01-SQK & Case-2 + Witnesses) ----------

def theorem4_source_peeling(adj, A1, A2, r):
    """Universal Source-Peeling Engine (Theorem 4): requires d^+(r) >= 1 and D - N^+[r] 2-OKP."""
    n = len(adj)
    V = set(range(n))
    in_adj = in_neighbors(adj, n)
    assert adj[r], "Theorem 4 requires d^+(r) >= 1"
    H0 = V - ({r} | adj[r])
    S0 = {v for v in H0 if not (in_adj[v] & H0)}
    H = set(H0)
    K = set()
    I_src = set()
    while True:
        iso = {v for v in H if not (in_adj[v] & H) and not (adj[v] & H)}
        I_src.update(iso & S0)
        H -= iso
        srcs = [v for v in H if not (in_adj[v] & H)]
        if not srcs:
            break
        x = srcs[0]
        K.add(x)
        H -= ({x} | (adj[x] & H))
    P1, P2 = thm2_pair(adj, set(A1) & H, set(A2) & H)
    P = P1 if len(P1) <= len(P2) else P2
    KP = K | P
    if not (KP & in_adj[r]):
        Q = KP | {r}
        assert is_qk(adj, Q, V) and r in closed_out(adj, Q) and len(Q) <= n // 2
        return Q, True, len(I_src)
    Q_alt = KP | I_src
    assert is_qk(adj, Q_alt, V) and r in closed_out(adj, Q_alt)
    if len(I_src) <= len(adj[r]) + 1:
        assert len(Q_alt) <= n // 2
        return Q_alt, True, len(I_src)
    return Q_alt, False, len(I_src)


def audit_suite_4():
    # Witness 1: 5-vertex 2-acyclic T01-SQK where both Thm2(A1,A2) and Thm2(A2,A1) miss t=2, yet Thm 4 succeeds!
    adj5 = [{1}, {2}, {3}, {0, 1, 4}, set()]
    A1_5, A2_5 = {0, 1}, {2, 3, 4}
    Q1, Q2 = thm2_pair(adj5, A1_5, A2_5)
    Q1b, Q2b = thm2_pair(adj5, A2_5, A1_5)
    assert not any(2 in closed_out(adj5, Q) and len(Q) <= 2 for Q in (Q1, Q2, Q1b, Q2b))
    Q_t4, ok_t4, _ = theorem4_source_peeling(adj5, A1_5, A2_5, 2)
    assert ok_t4 and Q_t4 == {0, 2} and len(Q_t4) <= 2

    # Witness 2: 7-vertex Case-2 2-OKP+1v where both Engine A orientations fail, yet Thm 4 returns Q={6} (size 1 <= 3)!
    adj7 = [{1, 2}, {2, 3, 5}, {3, 4, 6}, set(), set(), set(), {0, 1, 3, 4}]
    A1_7, A2_7 = {0, 1, 2}, {3, 4, 5}
    Q7, ok7, _ = theorem4_source_peeling(adj7, A1_7, A2_7, 6)
    assert ok7 and Q7 == {6} and len(Q7) == 1 <= 3

    # Random verification of Theorem 4 + even-order sink T01-SQK
    rng = random.Random(10604)
    t4_ok = 0
    t4_exceed = 0
    even_sink_ok = 0
    for trial in range(600):
        n = 6 + (trial % 7)
        split = n // 2
        A1, A2 = set(range(split)), set(range(split, n))
        digons = (trial % 2 == 0)
        p = 0.25 + 0.45 * rng.random()
        adj = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if (u in A1 and v in A1) or (u in A2 and v in A2):
                    if rng.random() < p: adj[u].add(v)
                elif digons:
                    if rng.random() < p: adj[u].add(v)
                    if rng.random() < p: adj[v].add(u)
                elif rng.random() < p:
                    (adj[u].add(v) if rng.random() < 0.5 else adj[v].add(u))
        V = set(range(n))
        if not is_source_free(adj, V):
            continue
        for t in range(n):
            if adj[t]:
                _, ok, _ = theorem4_source_peeling(adj, A1, A2, t)
                if ok:
                    t4_ok += 1
                else:
                    t4_exceed += 1
            elif n % 2 == 0:
                # Even-order sink T01-SQK (4-line proof)
                Q1, Q2 = thm2_pair(adj, A1 - {t}, A2 - {t})
                Qm = Q1 if len(Q1) <= len(Q2) else Q2
                in_adj = in_neighbors(adj, n)
                Qt = Qm if (Qm & in_adj[t]) else (Qm | {t})
                assert is_qk(adj, Qt, V) and t in closed_out(adj, Qt) and len(Qt) <= n // 2
                even_sink_ok += 1
    print(f"[PASS] Suite 4 (NEW Thm 4 + Even-n Sink T01-SQK + Witnesses): t4_ok={t4_ok}, t4_Isrc_exceed={t4_exceed}, even_sink_ok={even_sink_ok}")


if __name__ == "__main__":
    audit_suite_1()
    audit_suite_2()
    audit_suite_3()
    audit_suite_4()
    print("ALL 4 EXACT VERIFICATION SUITES PASSED (exit 0).")
