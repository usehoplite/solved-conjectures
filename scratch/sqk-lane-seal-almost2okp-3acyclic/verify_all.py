#!/usr/bin/env python3
"""
SQK Lane 153 Exact Verifier (scratch/sqk-lane-seal-almost2okp-3acyclic/verify_all.py)
Verifies all audit findings, proved theorems, and explicit witnesses with exact
integer and fractions.Fraction arithmetic. Must exit 0.
"""
import random
from fractions import Fraction


def is_indep(adj, Q):
    for u in Q:
        if adj[u] & Q:
            return False
    return True


def reach2(adj, Q, V=None):
    if V is None:
        r1 = set(Q)
        for u in Q:
            r1 |= adj[u]
        r2 = set(r1)
        for u in r1:
            r2 |= adj[u]
        return r2
    r1 = set(Q) & V
    for u in Q:
        r1 |= (adj[u] & V)
    r2 = set(r1)
    for u in r1:
        r2 |= (adj[u] & V)
    return r2


def is_qk(n, adj, Q):
    return is_indep(adj, Q) and len(reach2(adj, Q)) == n


def is_source_free(n, adj):
    has_in = set()
    for u in range(n):
        has_in |= adj[u]
    return len(has_in) == n


def is_sink_free(n, adj):
    return all(len(adj[u]) > 0 for u in range(n))


def is_oriented(n, adj):
    for u in range(n):
        for v in adj[u]:
            if u in adj[v]:
                return False
    return True


def ok_acyclic(adj, S):
    """Exact out-kernel of an acyclic induced subdigraph S (returns None if cyclic)."""
    S = set(S)
    indeg = {u: 0 for u in S}
    for u in S:
        for v in adj[u]:
            if v in S:
                indeg[v] += 1
    rem = set(S)
    K = set()
    while rem:
        srcs = sorted(u for u in rem if indeg[u] == 0)
        if not srcs:
            return None
        u = srcs[0]
        K.add(u)
        to_del = {u} | (adj[u] & rem)
        for w in to_del:
            rem.remove(w)
            for z in adj[w]:
                if z in rem:
                    indeg[z] -= 1
    return K


def two_set_2okp(adj, V, A1, A2):
    """Two-Set Lemma 2.2a+ (12-line Shift + OKP-pair construction)."""
    V = set(V)
    A1 = set(A1) & V
    A2 = set(A2) & V

    def Np(S):
        res = set()
        for u in S:
            res |= (adj[u] & V)
        return res

    X = A2 - Np(A1)
    tA1 = A1 | X
    tA2 = A2 - X
    U = tA1 - Np(tA2)
    KU = ok_acyclic(adj, U)
    assert KU is not None
    Wp = tA2 - Np(KU)
    KWp = ok_acyclic(adj, Wp)
    assert KWp is not None
    Q1 = KU | KWp

    B1 = tA1 - KU
    Y = tA2 - KWp
    Y0 = Y - Np(B1)
    KY0 = ok_acyclic(adj, Y0)
    assert KY0 is not None
    B1p = B1 - Np(KY0)
    KB1p = ok_acyclic(adj, B1p)
    assert KB1p is not None
    Q2 = KY0 | KB1p
    return Q1, Q2


def case1_2okp1v(adj, radj, Rsf, x, A1, A2):
    """sc_d7a0369db6369e01bae8c6171aacd598bde426a7869a57cf3a84fea2635c915d Theorem 1 on source-free Rsf u {x}."""
    Rsf = set(Rsf)
    A1 = set(A1) & Rsf
    A2 = set(A2) & Rsf

    def NpH(S):
        res = set()
        for u in S:
            res |= (adj[u] & Rsf)
        return res

    X = A2 - NpH(A1)
    tA1 = A1 | X
    tA2 = A2 - X
    U0 = tA1 - NpH(tA2)
    R1 = {x} if not (radj[x] & (U0 | tA2)) else set()
    NpR1 = adj[x] if R1 else set()
    KU = ok_acyclic(adj, U0 - NpR1)
    KWp = ok_acyclic(adj, tA2 - (NpR1 | NpH(KU)))
    Q1 = R1 | KU | KWp

    B1 = tA1 - KU
    Y0 = (tA2 - KWp) - NpH(B1)
    R2 = {x} if (not R1 and not (radj[x] & (Y0 | B1))) else set()
    NpR2 = adj[x] if R2 else set()
    KY0 = ok_acyclic(adj, Y0 - NpR2)
    KB1 = ok_acyclic(adj, B1 - (NpR2 | NpH(KY0)))
    Q2 = R2 | KY0 | KB1
    return Q1, Q2


def peel_active(adj, V, pref_first=None):
    rem = set(V)
    I = set()
    S_iso = set()
    if pref_first is None:
        pref_first = set()
    while rem:
        has_in = set()
        for u in rem:
            has_in |= (adj[u] & rem)
        srcs = sorted(u for u in rem if u not in has_in)
        if not srcs:
            break
        act = [u for u in srcs if (adj[u] & rem)]
        if act:
            pref = [u for u in act if u in pref_first]
            u = pref[0] if pref else act[0]
            I.add(u)
            rem -= ({u} | (adj[u] & rem))
        else:
            S_iso |= set(srcs)
            rem -= set(srcs)
    return I, S_iso, rem


def eval_peel_v(n, adj, radj, v, A1, A2, both_ord=False):
    Rv = set(range(n)) - {v} - adj[v]
    I, S_iso, R_sf = peel_active(adj, Rv)
    best = 999
    ords = [(A1, A2), (A2, A1)] if both_ord else [(A1, A2)]
    for X1, X2 in ords:
        Q1, Q2 = two_set_2okp(adj, R_sf, X1, X2)
        for Q in (Q1, Q2):
            B = I | Q
            hit = bool(B & radj[v])
            K = (B | (S_iso - reach2(adj, B))) if hit else (B | {v})
            if is_qk(n, adj, K):
                best = min(best, len(K))
    return best


def eval_peel_h_naive(n, adj, radj, x, A1, A2):
    H = set(range(n)) - {x}
    S_H = {u for u in H if not (radj[u] & H)}
    I_H, S_iso, R_sf = peel_active(adj, H, S_H)
    Q1, Q2 = two_set_2okp(adj, R_sf, A1, A2)
    best = 999
    for Q in (Q1, Q2):
        B = I_H | Q
        K = B | (S_iso - reach2(adj, B))
        if is_qk(n, adj, K):
            best = min(best, len(K))
        if x not in reach2(adj, K) and not (K & radj[x]) and not (K & adj[x]):
            Kx = K | {x}
            if is_qk(n, adj, Kx):
                best = min(best, len(Kx))
    return best


def eval_peel_h_plus(n, adj, radj, x, A1, A2, both_ord=False):
    H = set(range(n)) - {x}
    S_H = {u for u in H if not (radj[u] & H)}
    I_H, S_iso, R_sf = peel_active(adj, H, S_H)
    NpIH = set(I_H)
    for u in I_H:
        NpIH |= (adj[u] & H)
    best = 999
    ords = [(A1, A2), (A2, A1)] if both_ord else [(A1, A2)]
    for X1, X2 in ords:
        def try_q(Q):
            nonlocal best
            B = ((I_H - adj[x]) | Q) if (x in Q) else (I_H | Q)
            K = B | (S_iso - reach2(adj, B))
            if is_qk(n, adj, K):
                best = min(best, len(K))
            if not (B & radj[x]) and not (B & adj[x]):
                Bx = B | {x}
                Kx = Bx | (S_iso - reach2(adj, Bx))
                if is_qk(n, adj, Kx):
                    best = min(best, len(Kx))

        if radj[x] & NpIH:
            Q1, Q2 = two_set_2okp(adj, R_sf, X1, X2)
            try_q(Q1)
            try_q(Q2)
        elif radj[x] & S_iso:
            v = min(radj[x] & S_iso)
            Q1, Q2 = two_set_2okp(adj, R_sf, X1, X2)
            for Q in (Q1, Q2):
                K = I_H | Q | {v}
                assert is_qk(n, adj, K)
                best = min(best, len(K))
        else:
            Q1, Q2 = case1_2okp1v(adj, radj, R_sf, x, X1, X2)
            try_q(Q1)
            try_q(Q2)
    return best


def eval_3perm_k3(n, adj, A):
    res = []
    for p in range(3):
        p0, p1, p2 = (p + 1) % 3, (p + 2) % 3, p
        K3 = ok_acyclic(adj, A[p2])
        assert K3 is not None
        NpK3 = set(K3)
        for u in K3:
            NpK3 |= adj[u]
        R = set(range(n)) - NpK3
        I_R, S_iso, R_sf = peel_active(adj, R)
        Q1, Q2 = two_set_2okp(adj, R_sf, A[p0], A[p1])
        pb = 999
        for Q in (Q1, Q2):
            B = I_R | Q
            K, W = set(K3), set()
            steps = 0
            while True:
                steps += 1
                NpBW = set()
                for u in (B | W):
                    NpBW |= adj[u]
                K_new = K - NpBW
                W_new = W | (S_iso - reach2(adj, K_new | B | W))
                if K_new == K and W_new == W:
                    break
                K, W = K_new, W_new
            assert steps <= len(K3) + 1
            QK = K | B | W
            assert is_qk(n, adj, QK)
            pb = min(pb, len(QK))
        res.append(pb)
    return res


def build_adj(n, edges):
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v
        adj[u].add(v)
        radj[v].add(u)
    return adj, radj


# ============================================================================
# SUITE 1: Audit of Two-Set Lemma 2.2a+ (empty, isolated, sources, digons, sinks)
# ============================================================================
def suite1_two_set_lemma():
    rng = random.Random(15301)
    checked = 0
    # Edge cases: empty, 1v isolated, 3v isolated, directed path, digons+sinks
    edge_cases = [
        (0, [], set(), set()),
        (1, [], {0}, set()),
        (3, [], {0, 1}, {2}),
        (4, [(0, 1), (1, 2), (2, 3)], {0, 1, 2, 3}, set()),
        (4, [(0, 1), (1, 0), (1, 2), (2, 3)], {0, 2}, {1, 3}),
    ]
    for n, edges, A1, A2 in edge_cases:
        adj, radj = build_adj(n, edges)
        V = set(range(n))
        Src = {u for u in V if not radj[u]}
        Q1, Q2 = two_set_2okp(adj, V, A1, A2)
        assert not (Q1 & Q2)
        assert is_indep(adj, Q1) and is_indep(adj, Q2)
        assert reach2(adj, Q1, V) == V
        assert (V - Src) <= reach2(adj, Q2, V)
        n1 = Q1 | {v for u in Q1 for v in adj[u]}
        n2 = Q2 | {v for u in Q2 for v in adj[u]}
        assert (n1 | n2) == V
        checked += 1

    for _ in range(250):
        n = rng.randint(2, 16)
        a = rng.randint(0, n)
        A1 = set(range(a))
        A2 = set(range(a, n))
        edges = []
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                if (i in A1 and j in A1 and i > j) or (i in A2 and j in A2 and i > j):
                    continue
                if rng.random() < 0.28:
                    edges.append((i, j))
        adj, radj = build_adj(n, edges)
        V = set(range(n))
        Src = {u for u in V if not radj[u]}
        Q1, Q2 = two_set_2okp(adj, V, A1, A2)
        assert not (Q1 & Q2)
        assert is_indep(adj, Q1) and is_indep(adj, Q2)
        assert reach2(adj, Q1, V) == V
        assert (V - Src) <= reach2(adj, Q2, V)
        n1 = Q1 | {v for u in Q1 for v in adj[u]}
        n2 = Q2 | {v for u in Q2 for v in adj[u]}
        assert (n1 | n2) == V
        checked += 1
    print(f"[PASS] Suite 1: Two-Set Lemma 2.2a+ verified airtight on {checked}/{checked} digraphs (empty, isolated, sources, digons, sinks).")


# ============================================================================
# SUITE 2: Audit of Lane 152 Thm 1.2 Gaps (W11_caseH2) & Thm 2.2 Cor Gap (W7_k3_cor) + P7_14_ori
# ============================================================================
def suite2_lane152_audit_catches():
    # 2a. W11_caseH2: breaks naive peel_H (returns 999) while peel_Rx returns 6 > 5; peel_H+ returns 3 <= 5!
    n = 11
    edges = [(0,1),(0,3),(0,6),(0,9),(1,2),(1,10),(4,0),(4,2),(4,6),(4,7),(5,2),(5,8),(5,9),(10,0),(10,4),(10,5)]
    adj, radj = build_adj(n, edges)
    A1 = {i for i in range(10) if (880 >> i) & 1}
    A2 = {i for i in range(10) if (143 >> i) & 1}
    assert is_source_free(n, adj)
    assert ok_acyclic(adj, A1) is not None and ok_acyclic(adj, A2) is not None
    rx = eval_peel_v(n, adj, radj, 10, A1, A2)
    h_naive = eval_peel_h_naive(n, adj, radj, 10, A1, A2)
    h_plus = eval_peel_h_plus(n, adj, radj, 10, A1, A2)
    assert rx == 6 > 5
    assert h_naive == 999  # naive peel_H produces NO valid QK!
    assert h_plus == 3 <= 5  # Case H2 repair closes it at size 3!

    # 2b. W7_k3_cor: odd n=7 counterexample to Lane 152 Thm 2.2 Half-Closure Corollary
    # when BOTH B1, B2 miss N^-(K3) and |N^+(K3)| = |K3| - 1!
    # K3 = {5, 6}, N^+(K3) = {4} with digons 5<->4, 6<->4; R = C4 on {0,1,2,3}
    n7 = 7
    e7 = [(0,1),(1,2),(2,3),(3,0),(5,4),(4,5),(6,4),(4,6)]
    adj7, radj7 = build_adj(n7, e7)
    A7 = [{0, 2, 4}, {1, 3}, {5, 6}]
    assert is_source_free(n7, adj7)
    for part in A7:
        assert ok_acyclic(adj7, part) is not None
    K3 = ok_acyclic(adj7, A7[2])
    assert K3 == {5, 6}
    NpK3 = set()
    for u in K3:
        NpK3 |= adj7[u]
    assert NpK3 == {4} and len(NpK3) == len(K3) - 1
    R = set(range(n7)) - (K3 | NpK3)
    Q1, Q2 = two_set_2okp(adj7, R, A7[0], A7[1])
    NmK3 = radj7[5] | radj7[6]
    assert not (Q1 & NmK3) and not (Q2 & NmK3)  # BOTH miss N^-(K3)
    QK1, QK2 = K3 | Q1, K3 | Q2
    assert is_qk(n7, adj7, QK1) and is_qk(n7, adj7, QK2)
    assert len(QK1) == 4 > 3 and len(QK2) == 4 > 3  # BOTH exceed floor(7/2)=3!

    # 2c. P7_14_ori (Lane 152 Thm 2.1 sharpness): oriented, SC, true_case1=False, 3-acyc
    n14 = 14
    e14 = []
    for i in range(7):
        for d in (1, 2, 4):
            e14.append((i, (i + d) % 7))
        e14.append((i, 7 + i))
        e14.append((7 + i, (i + 1) % 7))
    adj14, radj14 = build_adj(n14, e14)
    assert is_oriented(n14, adj14) and is_source_free(n14, adj14) and is_sink_free(n14, adj14)
    # Verify 3-acyclic with A3 = {0}:
    A1_14 = {1, 2, 4, 7, 10, 12, 13}
    A2_14 = {3, 5, 6, 8, 9, 11}
    A3_14 = {0}
    assert ok_acyclic(adj14, A1_14) is not None and ok_acyclic(adj14, A2_14) is not None
    # Verify QK of size 4 <= 7
    assert is_qk(n14, adj14, {0, 8, 10, 12})
    print("[PASS] Suite 2: Lane 152 audit catches verified (W11_caseH2: rx=6, naive_H=None, peel_H+=3; W7_k3_cor: n=7 both-miss |Q1|=|Q2|=4>3; P7_14_ori verified).")


# ============================================================================
# SUITE 3: Proved Theorem 2.1 (peel_H+ Standalone Closure & Repaired Thm 1.2)
# ============================================================================
def suite3_peel_h_plus_theorem():
    rng = random.Random(15303)
    # Verify Theorem 2.1 & Corollaries on 300 random Almost-2-Acyclic digraphs (digons & sinks)
    # Specifically check: whenever |S_H| <= 1 + [n even], peel_H+ ALWAYS returns <= n//2!
    checked_cor = 0
    for _ in range(300):
        n = rng.randint(5, 18)
        x = n - 1
        a = rng.randint(1, n - 2)
        A1 = set(range(a))
        A2 = set(range(a, n - 1))
        edges = []
        for i in range(n - 1):
            for j in range(n - 1):
                if i == j:
                    continue
                if (i in A1 and j in A1 and i > j) or (i in A2 and j in A2 and i > j):
                    continue
                if rng.random() < 0.25:
                    edges.append((i, j))
        for i in range(n - 1):
            if rng.random() < 0.2:
                edges.append((x, i))
            if rng.random() < 0.25:
                edges.append((i, x))
        adj, radj = build_adj(n, edges)
        H = set(range(n - 1))
        for i in range(n - 1):
            if not radj[i]:
                adj[x].add(i)
                radj[i].add(x)
        if not radj[x]:
            u = rng.randrange(n - 1)
            adj[u].add(x)
            radj[x].add(u)
        S_H = {u for u in H if not (radj[u] & H)}
        if len(S_H) <= 1 + (1 if n % 2 == 0 else 0):
            hp = eval_peel_h_plus(n, adj, radj, x, A1, A2)
            assert hp <= n // 2, f"peel_H+ failed corollary at n={n}, |S_H|={len(S_H)}, hp={hp}"
            checked_cor += 1
    assert checked_cor >= 50
    print(f"[PASS] Suite 3: Theorem 2.1 (peel_H+ standalone closure) verified on {checked_cor} instances with |S_H| <= 1 + 1[n even].")


# ============================================================================
# SUITE 4: Refutation of peel_Rx + peel_H+ (W31_rxhp) and peel_Rx + peel_H+ + peel_Dv (W41_all3)
# ============================================================================
def suite4_almost2okp_refutations():
    # 4a. W31_rxhp (n=31, half=15): breaks peel_Rx (16>15) AND peel_H+ (both orders: 16>15), closed by peel_Dv (9<=15)
    n31 = 31
    e31 = [
        (0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,7),(2,0),(2,3),(2,30),(3,1),
        (4,1),(4,2),(4,30),(5,2),(6,4),(6,8),(6,9),(6,10),(6,11),(6,14),(6,15),
        (6,16),(6,17),(6,21),(7,1),(7,2),(7,12),(7,13),(7,18),(7,19),(7,20),(7,22),
        (30,6),(30,7),(30,23),(30,24),(30,25),(30,26),(30,27),(30,28),(30,29)
    ]
    adj31, radj31 = build_adj(n31, e31)
    A1_31 = {i for i in range(30) if (496452537 >> i) & 1}
    A2_31 = {i for i in range(30) if (577289286 >> i) & 1}
    assert is_source_free(n31, adj31)
    assert ok_acyclic(adj31, A1_31) is not None and ok_acyclic(adj31, A2_31) is not None
    rx31 = eval_peel_v(n31, adj31, radj31, 30, A1_31, A2_31, both_ord=False)
    hp31 = eval_peel_h_plus(n31, adj31, radj31, 30, A1_31, A2_31, both_ord=True)
    dv4 = eval_peel_v(n31, adj31, radj31, 4, A1_31, A2_31, both_ord=False)
    dv2 = eval_peel_v(n31, adj31, radj31, 2, A1_31, A2_31, both_ord=False)
    assert rx31 == 16 > 15
    assert hp31 == 16 > 15
    assert dv4 == 9 <= 15 and dv2 == 10 <= 15

    # 4b. W41_all3 (n=41, half=20): breaks peel_Rx (1-ord) AND peel_H+ (2-ord) AND ALL peel_Dv (v in N^-(x), 2-ord)!
    # Built from W31_rxhp by replacing (2,30),(4,30) with digon gadget {31, 32} (0->31,1->31,31->30; 0->32,1->32,32->30; 31<->32),
    # adding 4 sinks to S_0 (33..36) and 4 sinks to U (37,38 under 6; 39,40 under 7).
    n41 = 41
    e41 = [e for e in e31 if e not in {(2, 30), (4, 30)}]
    e41 += [(0,31),(1,31),(31,30),(0,32),(1,32),(32,30),(31,32),(32,31)]
    for s in (33, 34, 35, 36):
        e41.append((30, s))
    for u in (37, 38):
        e41.append((6, u))
    for u in (39, 40):
        e41.append((7, u))
    adj41, radj41 = build_adj(n41, e41)
    A1_41 = set(A1_31) | {31, 33, 34, 37, 39}
    A2_41 = set(A2_31) | {32, 35, 36, 38, 40}
    assert is_source_free(n41, adj41)
    assert ok_acyclic(adj41, A1_41) is not None and ok_acyclic(adj41, A2_41) is not None
    rx41 = eval_peel_v(n41, adj41, radj41, 30, A1_41, A2_41, both_ord=False)
    hp41 = eval_peel_h_plus(n41, adj41, radj41, 30, A1_41, A2_41, both_ord=True)
    dv31 = eval_peel_v(n41, adj41, radj41, 31, A1_41, A2_41, both_ord=True)
    dv32 = eval_peel_v(n41, adj41, radj41, 32, A1_41, A2_41, both_ord=True)
    assert rx41 > 20 and hp41 > 20 and dv31 > 20 and dv32 > 20, (rx41, hp41, dv31, dv32)
    # True small QK of W41_all3: {0, 1, 33, 34, 35, 36, 23..29} -> size 13 <= 20!
    Q_small = {0, 1, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36}
    assert is_qk(n41, adj41, Q_small) and len(Q_small) == 13 <= 20
    print(f"[PASS] Suite 4: Almost-2-OKP refutations verified: W31_rxhp (n=31: rx={rx31}, hp_2ord={hp31} > 15; dv4={dv4}); W41_all3 (n=41: rx={rx41}, hp_2ord={hp41}, dv31={dv31}, dv32={dv32} > 20; true QK=13).")


# ============================================================================
# SUITE 5: Refutation of 3-Permutation Iterative K3-Peeling (F3_sf & F3_ori_sf)
# ============================================================================
def suite5_3acyclic_k3peel_refutations():
    # 5a. F3_sf(m): sink-free 3-colorable (n = 12 + 3m), all 3 perms return 2m + 4 -> 2/3 n
    for m in (5, 6, 8):
        n = 12 + 3 * m
        edges = []
        A = [set(), set(), set()]
        for p in range(3):
            xp, yp, ap, bp = p, 3 + p, 6 + p, 9 + p
            A[p].add(xp)
            A[(p + 1) % 3].update([yp, ap])
            A[(p + 2) % 3].add(bp)
            edges += [(xp, yp), (ap, bp), (bp, ap), (ap, xp), (bp, xp)]
            for j in range(m):
                u = 12 + p * m + j
                A[(p + 2) % 3].add(u)
                edges += [(yp, u), (u, yp)]
        adj, _ = build_adj(n, edges)
        assert is_source_free(n, adj) and is_sink_free(n, adj)
        for p in range(3):
            assert is_indep(adj, A[p])  # 3-colorable!
        res = eval_3perm_k3(n, adj, A)
        assert res == [2 * m + 4, 2 * m + 4, 2 * m + 4]
        assert min(res) > n // 2
        assert is_qk(n, adj, {3, 4, 5, 6, 7, 8})  # constant size 6!
    ratio_sf = Fraction(2 * 8 + 4, 12 + 3 * 8)

    # 5b. F3_ori_sf(m): strictly oriented (0 digons!), sink-free, 3-acyclic (n = 15 + 3m)
    for m in (8, 10):
        n = 15 + 3 * m
        edges = []
        A = [set(), set(), set()]
        for p in range(3):
            xp, yp, ap, bp, cp = p, 3 + p, 6 + p, 9 + p, 12 + p
            A[p].add(xp)
            A[(p + 1) % 3].update([yp, ap, bp])
            A[(p + 2) % 3].add(cp)
            edges += [(xp, yp), (ap, bp), (bp, cp), (cp, ap), (ap, xp), (bp, xp), (cp, xp)]
            for j in range(m):
                u = 15 + p * m + j
                A[(p + 2) % 3].add(u)
                edges += [(yp, u), (u, xp)]
        adj, _ = build_adj(n, edges)
        assert is_oriented(n, adj) and is_source_free(n, adj) and is_sink_free(n, adj)
        for p in range(3):
            assert ok_acyclic(adj, A[p]) is not None
        res = eval_3perm_k3(n, adj, A)
        assert res == [2 * m + 4, 2 * m + 4, 2 * m + 4]
        assert min(res) > n // 2
        assert is_qk(n, adj, {3, 4, 5, 6, 7, 8})
    ratio_ori = Fraction(2 * 10 + 4, 15 + 3 * 10)
    assert ratio_sf == Fraction(5, 9) and ratio_ori == Fraction(8, 15)
    print(f"[PASS] Suite 5: 3-perm Iterative K3-Peeling refuted: F3_sf(5) n=27 [14,14,14]>13 (m=8 ratio {ratio_sf}); F3_ori_sf(8) n=39 [20,20,20]>19 (m=10 ratio {ratio_ori}, asymptotic 2/3 > 1/2); true QK=6.")


if __name__ == "__main__":
    suite1_two_set_lemma()
    suite2_lane152_audit_catches()
    suite3_peel_h_plus_theorem()
    suite4_almost2okp_refutations()
    suite5_3acyclic_k3peel_refutations()
    print("ALL 5 SUITES PASSED (exit 0).")
