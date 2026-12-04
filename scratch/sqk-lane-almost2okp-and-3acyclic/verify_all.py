#!/usr/bin/env python3
"""
Self-contained exact integer / fractions.Fraction verifier for:
  1. Independent Audit of Lane 148 (sc_4871a5157dcb0fad23464e0d79ac4e85bf254bc4a80c49434c2af35e5874266c) Theorems 2.1, 2.2 / Lemma 2.2a+, Prop 2.3.
  2. Almost-2-OKP (D = H u {x}, H 2-OKP, arbitrary digons & sinks) Standalone Peeling Theorems
     and sharp obstruction witnesses (W17_RxHDu, W10_peelRx_sink, W10_peelRx_sc).
  3. General 3-Acyclic (chi_vec <= 3) True-Case-1 Boundary (P7_14_ori, n=14) and
     Theorem 2.2 (Iterative K3-Peeling + Two-Set 2-OKP Lifting).
"""
from fractions import Fraction
import random


class Digraph:
    def __init__(self, n, arcs=None):
        self.n = n
        self.out = [set() for _ in range(n)]
        self.inn = [set() for _ in range(n)]
        if arcs:
            for u, v in arcs:
                self.add_arc(u, v)

    def add_arc(self, u, v):
        if u != v:
            self.out[u].add(v)
            self.inn[v].add(u)

    def is_oriented(self):
        return all(not (self.out[u] & self.inn[u]) for u in range(self.n))

    def is_source_free(self, subset=None):
        S = set(range(self.n)) if subset is None else set(subset)
        return all(bool(self.inn[v] & S) for v in S)

    def is_sc(self):
        for adj in (self.out, self.inn):
            vis = {0}
            stack = [0]
            while stack:
                u = stack.pop()
                for v in adj[u]:
                    if v not in vis:
                        vis.add(v)
                        stack.append(v)
            if len(vis) != self.n:
                return False
        return True

    def sources(self, subset=None):
        S = set(range(self.n)) if subset is None else set(subset)
        return {v for v in S if not (self.inn[v] & S)}

    def nplus(self, S, mask=None):
        res = set()
        for u in S:
            res |= self.out[u]
        return res if mask is None else (res & mask)

    def reach2(self, Q, mask=None):
        S = set(range(self.n)) if mask is None else set(mask)
        r1 = (set(Q) & S) | self.nplus(Q, S)
        r2 = r1 | self.nplus(r1, S)
        return r2

    def is_independent(self, Q):
        Q = set(Q)
        return all(not (self.out[u] & Q) for u in Q)

    def is_qk(self, Q, mask=None):
        S = set(range(self.n)) if mask is None else set(mask)
        Q = set(Q)
        return Q.issubset(S) and self.is_independent(Q) and self.reach2(Q, S) == S

    def is_acyclic(self, subset):
        rem = set(subset)
        while rem:
            srcs = {v for v in rem if not (self.inn[v] & rem)}
            if not srcs:
                return False
            rem -= srcs
        return True

    def all_qks(self):
        qks = []
        all_v = set(range(self.n))
        def bt(idx, cur, forbidden):
            if idx == self.n:
                if cur and self.reach2(cur) == all_v:
                    qks.append(frozenset(cur))
                return
            bt(idx + 1, cur, forbidden)
            if idx not in forbidden:
                bt(idx + 1, cur | {idx}, forbidden | self.out[idx] | self.inn[idx])
        bt(0, set(), set())
        return qks


def ok_acyclic(D, mask):
    rem = set(mask)
    K = set()
    while rem:
        s = next(v for v in sorted(rem) if not (D.inn[v] & rem))
        K.add(s)
        rem -= ({s} | D.out[s])
    return K


def two_set_2okp(D, M, A1, A2):
    """Two-Set Lemma 2.2a+ on D[M] with 2-acyclic (2-OKP) partition A1 u A2."""
    M = set(M)
    A1 = set(A1) & M
    A2 = set(A2) & M
    X = A2 - D.nplus(A1, M)
    tA1 = A1 | X
    tA2 = A2 - X

    def ok_tA1(Z):
        KX = ok_acyclic(D, Z & X)
        Z1 = (Z & A1) - D.nplus(KX, M)
        return KX | ok_acyclic(D, Z1)

    U = tA1 - D.nplus(tA2, M)
    KU = ok_tA1(U)
    Wp = tA2 - D.nplus(KU, M)
    KWp = ok_acyclic(D, Wp)
    Q1 = KU | KWp

    B1 = tA1 - KU
    Y = tA2 - KWp
    Y0 = Y - D.nplus(B1, M)
    KY0 = ok_acyclic(D, Y0)
    B1p = B1 - D.nplus(KY0, M)
    KB1p = ok_tA1(B1p)
    Q2 = KY0 | KB1p
    return Q1, Q2


def build_p7_digon():
    """P7^{<->} (n=14): P7 on 0..6 with digon leaves i <-> 7+i."""
    D = Digraph(14)
    for i in range(7):
        for d in (1, 2, 4):
            D.add_arc(i, (i + d) % 7)
        D.add_arc(i, 7 + i)
        D.add_arc(7 + i, i)
    return D


def build_p7_ori():
    """P7^{ori} (n=15): P7 on 0..6, i -> 7+i -> 14, and 14 -> 0."""
    D = Digraph(15)
    for i in range(7):
        for d in (1, 2, 4):
            D.add_arc(i, (i + d) % 7)
        D.add_arc(i, 7 + i)
        D.add_arc(7 + i, 14)
    D.add_arc(14, 0)
    return D


def build_p7_14_ori():
    """P7_14_ori (n=14): oriented SC 3-acyclic with true_case1 = 0."""
    D = Digraph(14)
    for i in range(7):
        for d in (1, 2, 4):
            D.add_arc(i, (i + d) % 7)
        D.add_arc(i, 7 + i)
        D.add_arc(7 + i, (i + 1) % 7)
    return D


def check_3acyclic_case1_exact(D):
    """Return (min_a3, sf_at_min, has_any_sf_H, has_true_case1) via exact subset DP."""
    n = D.n
    N = 1 << n
    in_mask = [0] * n
    for v in range(n):
        m = 0
        for u in D.inn[v]:
            m |= (1 << u)
        in_mask[v] = m
    acyc = bytearray(N)
    acyc[0] = 1
    for m in range(1, N):
        mm = m
        while mm:
            lsb = mm & -mm
            v = lsb.bit_length() - 1
            mm ^= lsb
            if (in_mask[v] & m) == 0 and acyc[m ^ lsb]:
                acyc[m] = 1
                break
    all_m = N - 1
    min_a3 = n + 1
    sf_at_min = 0
    has_any_sf_H = False
    has_true_case1 = False

    def is_sf(mask):
        mm = mask
        while mm:
            lsb = mm & -mm
            v = lsb.bit_length() - 1
            mm ^= lsb
            if (in_mask[v] & mask) == 0:
                return False
        return True

    for a3 in range(N):
        if not acyc[a3]:
            continue
        H = all_m ^ a3
        if H == 0:
            continue
        # Check H is 2-acyclic
        two_ac = False
        a1 = H
        while True:
            if acyc[a1] and acyc[H ^ a1]:
                two_ac = True
                break
            if a1 == 0:
                break
            a1 = (a1 - 1) & H
        if not two_ac:
            continue
        sz = a3.bit_count()
        sfH = is_sf(H)
        if sfH:
            has_any_sf_H = True
            # Check A3 <= N^+(H)
            mm = a3
            ok_np = True
            while mm:
                lsb = mm & -mm
                v = lsb.bit_length() - 1
                mm ^= lsb
                if (in_mask[v] & H) == 0:
                    ok_np = False
                    break
            if ok_np:
                has_true_case1 = True
        if sz < min_a3:
            min_a3 = sz
            sf_at_min = 1 if sfH else 0
        elif sz == min_a3 and sfH:
            sf_at_min += 1
    return min_a3, sf_at_min, has_any_sf_H, has_true_case1


def verify_strongsim_cert(D, qk_list):
    """Exact Fraction verification of uniform StrongSim certificate."""
    k = len(qk_list)
    p = Fraction(1, k)
    for Q in qk_list:
        assert D.is_qk(Q), f"Not a valid QK: {Q}"
    min_cov = Fraction(1, 1)
    max_mem = Fraction(0, 1)
    for v in range(D.n):
        mem = sum((p for Q in qk_list if v in Q), Fraction(0, 1))
        cov = sum((p for Q in qk_list if v in Q or (D.inn[v] & set(Q))), Fraction(0, 1))
        assert mem <= Fraction(1, 2), f"v={v} mem={mem} > 1/2"
        assert cov >= Fraction(1, 2), f"v={v} cov={cov} < 1/2"
        max_mem = max(max_mem, mem)
        min_cov = min(min_cov, cov)
    return max_mem, min_cov


def peel_active_sources(D, M, priority_set=None):
    rem = set(M)
    I = set()
    while True:
        pick = None
        passes = (0, 1) if priority_set is not None else (1,)
        for p in passes:
            for s in sorted(rem):
                if (D.inn[s] & rem) or not (D.out[s] & rem):
                    continue
                if p == 0 and s not in priority_set:
                    continue
                pick = s
                break
            if pick is not None:
                break
        if pick is None:
            break
        I.add(pick)
        rem -= ({pick} | D.out[pick])
    S_iso = {s for s in rem if not (D.inn[s] & rem)}
    R_sf = rem - S_iso
    return I, S_iso, R_sf


def eval_peel_Rx(D, x, A1, A2):
    M = set(range(D.n)) - ({x} | D.out[x])
    I, S_iso, R_sf = peel_active_sources(D, M, priority_set=M - D.inn[x])
    Q1, Q2 = two_set_2okp(D, R_sf, A1, A2)
    cands = []
    for Q0 in (Q1, Q2):
        B = I | Q0
        if not (B & D.inn[x]):
            Q = B | {x}
        else:
            U = S_iso - D.reach2(B)
            Q = B | U
        assert D.is_qk(Q), f"peel_Rx produced invalid QK: {Q}"
        cands.append(Q)
    return min(cands, key=len)


def eval_peel_H(D, x, A1, A2):
    H = set(range(D.n)) - {x}
    S_H = D.sources(H)
    I, S_iso, R_sf = peel_active_sources(D, H, priority_set=S_H)
    Q1, Q2 = two_set_2okp(D, R_sf, A1, A2)
    cands = []
    for Q0 in (Q1, Q2):
        B = I | Q0
        U = S_iso - D.reach2(B)
        for Q in (B | U, B, B | {x}):
            if D.is_qk(Q):
                cands.append(Q)
    return min(cands, key=len) if cands else None


def eval_k3_peel_iter(D, A1, A2, A3):
    K3 = ok_acyclic(D, A3)
    rem = set(range(D.n)) - (K3 | D.nplus(K3))
    I, S_iso, R_sf = peel_active_sources(D, rem)
    Q1, Q2 = two_set_2okp(D, R_sf, A1, A2)
    cands = []
    for Q0 in (Q1, Q2):
        B = I | Q0
        Kcur = K3 - D.nplus(B)
        Ucur = set()
        while True:
            Unew = S_iso - D.reach2(B | Kcur | Ucur)
            if not Unew:
                break
            Ucur |= Unew
            Kcur -= D.nplus(Ucur)
        Q = B | Kcur | Ucur
        assert D.is_qk(Q), f"Iter K3-peel produced invalid QK: {Q}"
        cands.append(Q)
    return min(cands, key=len)


def suite1_audit_l148():
    # 1a. Two-Set Lemma 2.2a+ (empty, isolated, digons, sinks, sources)
    # Empty
    D0 = Digraph(0)
    Q1, Q2 = two_set_2okp(D0, set(), set(), set())
    assert Q1 == set() and Q2 == set()
    # Isolated vertex
    D1 = Digraph(1)
    Q1, Q2 = two_set_2okp(D1, {0}, {0}, set())
    assert Q1 == {0} and Q2 == set() and len(Q2) <= 0
    # 200 random source-bearing 2-OKP digraphs with digons & sinks
    rng = random.Random(148)
    for t in range(200):
        n = rng.randint(2, 14)
        m1 = rng.randint(0, n)
        A1, A2 = set(range(m1)), set(range(m1, n))
        D = Digraph(n)
        for i in range(m1):
            for j in range(i + 1, m1):
                if rng.random() < 0.35:
                    D.add_arc(i, j)
        for i in range(m1, n):
            for j in range(i + 1, n):
                if rng.random() < 0.35:
                    D.add_arc(i, j)
        for i in range(m1):
            for j in range(m1, n):
                if rng.random() < 0.25:
                    D.add_arc(i, j)
                if rng.random() < 0.25:
                    D.add_arc(j, i)
        V = set(range(n))
        Src = D.sources(V)
        Q1, Q2 = two_set_2okp(D, V, A1, A2)
        assert Q1.isdisjoint(Q2)
        assert D.is_independent(Q1) and D.is_independent(Q2)
        assert D.reach2(Q1) == V
        assert (V - Src).issubset(D.reach2(Q2))
        assert (Q1 | D.nplus(Q1) | Q2 | D.nplus(Q2)) == V
        assert min(len(Q1), len(Q2)) <= n // 2

    # 1b. P7^{<->} (n=14) & P7^{ori} (n=15): 0 disj pairs, 4-QK StrongSim, audit separation
    P7d = build_p7_digon()
    assert P7d.is_sc()
    qks_d = P7d.all_qks()
    assert len(qks_d) == 57
    assert all(q1 & q2 for i, q1 in enumerate(qks_d) for q2 in qks_d[i + 1:])
    cert_d = [{0, 8, 10, 12, 13}, {1, 7, 11, 13}, {4, 7, 8, 9, 10}, {6, 9, 11, 12}]
    max_m, min_c = verify_strongsim_cert(P7d, cert_d)
    assert max_m == Fraction(1, 2) and min_c == Fraction(1, 2)

    P7o = build_p7_ori()
    assert P7o.is_sc() and P7o.is_oriented()
    qks_o = P7o.all_qks()
    assert len(qks_o) == 56
    assert all(q1 & q2 for i, q1 in enumerate(qks_o) for q2 in qks_o[i + 1:])
    # Same 4 QKs work on P7^{ori} (each hits 7..13, 1-reaching 14)!
    max_mo, min_co = verify_strongsim_cert(P7o, cert_d)
    assert max_mo == Fraction(1, 2) and min_co == Fraction(1, 2)

    # Audit catch on Theorem 2.1: P7^{ori} has non-minimal sf H (A3={0,7}) yet true_case1=0!
    assert P7o.is_acyclic({0, 7})
    H_nonmin = set(range(15)) - {0, 7}
    assert P7o.is_source_free(H_nonmin)
    assert P7o.is_acyclic({1, 2, 3, 14}) and P7o.is_acyclic(H_nonmin - {1, 2, 3, 14})
    assert not (P7o.inn[7] & H_nonmin)  # 7 not in N^+(H_nonmin)!
    ma3, sfmin, any_sf, tc1 = check_3acyclic_case1_exact(P7o)
    assert (ma3, sfmin, any_sf, tc1) == (1, 0, True, False)

    print("[PASS] Suite 1: Lane 148 Audit (Two-Set Lemma 2.2a+ on 202 digraphs; "
          "P7^{<->} 57 QKs & P7^{ori} 56 QKs 0 disj pairs, exact 4-QK StrongSim 1/2; "
          "Thm 2.1 separation on P7^{ori}: any_sf_H=True vs true_case1=False)")


def suite2_almost2okp():
    # 2a. W17_RxHDu: breaks naive two_set_2okp on Rx, H, and all D_u (best=11 > 8),
    #     closed to size 2 by both peel_Rx and peel_H!
    k = 10
    n = k + 7
    x = n - 1
    A1 = {0, 1, 2}
    A2 = set(range(3, 16))
    W17 = Digraph(n)
    W17.add_arc(x, 0)
    W17.add_arc(x, 1)
    for i in range(3, 3 + k):
        W17.add_arc(0, i)
    W17.add_arc(1, 13)
    W = [2, 14, 15]
    for t in range(3):
        W17.add_arc(W[t], W[(t + 1) % 3])
        W17.add_arc(W[t], x)
        W17.add_arc(W[t], 0)
        for i in range(3, 3 + k):
            W17.add_arc(i, W[t])
        W17.add_arc(13, W[t])
    assert W17.is_source_free() and W17.is_acyclic(A1) and W17.is_acyclic(A2)
    q_rx = eval_peel_Rx(W17, x, A1, A2)
    q_h = eval_peel_H(W17, x, A1, A2)
    assert len(q_rx) == 2 and len(q_h) == 2

    # 2b. W10_peelRx (sink-bearing & sink-free SC): breaks peel_Rx alone (6 > 5),
    #     closed to size 2 by peel_H via Theorem 1.2 (Y <= S_H cancellation)!
    for make_sc in (False, True):
        # 0=y, 1..5=S_iso, 6,7,8=C3, 9=x
        D10 = Digraph(10)
        D10.add_arc(9, 0)
        for s in range(1, 6):
            D10.add_arc(0, s)
            if make_sc:
                D10.add_arc(s, 9)
        D10.add_arc(6, 7); D10.add_arc(7, 8); D10.add_arc(8, 6)
        D10.add_arc(6, 9); D10.add_arc(7, 9); D10.add_arc(8, 9)
        if make_sc:
            D10.add_arc(0, 6)
        A1_10 = {0, 6}
        A2_10 = {1, 2, 3, 4, 5, 7, 8}
        assert D10.is_source_free() and D10.is_acyclic(A1_10) and D10.is_acyclic(A2_10)
        if make_sc:
            assert D10.is_sc()
        qr = eval_peel_Rx(D10, 9, A1_10, A2_10)
        qh = eval_peel_H(D10, 9, A1_10, A2_10)
        assert len(qr) == 6 > 5  # peel_Rx fails!
        assert len(qh) == 2 <= 5  # peel_H closes!

    # 2c. 200 random Almost-2-OKP digraphs (digons & sinks): 100% closed by peel_Rx + peel_H
    rng = random.Random(2026)
    tested = 0
    for _ in range(250):
        n = rng.randint(5, 16)
        x = n - 1
        m1 = rng.randint(1, n - 2)
        A1, A2 = set(range(m1)), set(range(m1, n - 1))
        D = Digraph(n)
        for i in range(m1):
            for j in range(i + 1, m1):
                if rng.random() < 0.3:
                    D.add_arc(i, j)
        for i in range(m1, n - 1):
            for j in range(i + 1, n - 1):
                if rng.random() < 0.3:
                    D.add_arc(i, j)
        for i in range(m1):
            for j in range(m1, n - 1):
                if rng.random() < 0.2:
                    D.add_arc(i, j)
                if rng.random() < 0.2:
                    D.add_arc(j, i)
        for i in range(n - 1):
            if not D.inn[i]:
                D.add_arc(x, i)
            else:
                if rng.random() < 0.2:
                    D.add_arc(x, i)
                if rng.random() < 0.25:
                    D.add_arc(i, x)
        if not D.inn[x]:
            D.add_arc(rng.randint(0, n - 2), x)
        if not D.is_source_free():
            continue
        tested += 1
        qr = eval_peel_Rx(D, x, A1, A2)
        qh = eval_peel_H(D, x, A1, A2)
        best = len(qr) if qh is None else min(len(qr), len(qh))
        assert best <= n // 2

    print(f"[PASS] Suite 2: Almost-2-OKP (W17_RxHDu peel=2<=8; W10_peelRx sink & SC: "
          f"peel_Rx=6>5 -> peel_H=2<=5; {tested}/{tested} random Almost-2-OKP closed <= floor(n/2))")


def suite3_3acyclic():
    # 3a. P7_14_ori (n=14): strictly beats P7^ori (n=15) for oriented SC 3-acyclic true_case1=0
    G14 = build_p7_14_ori()
    assert G14.is_oriented() and G14.is_sc()
    ma3, sfmin, any_sf, tc1 = check_3acyclic_case1_exact(G14)
    assert (ma3, sfmin, tc1) == (1, 0, False)
    qks14 = G14.all_qks()
    dp14 = sum(1 for i, q1 in enumerate(qks14) for q2 in qks14[i + 1:] if not (q1 & q2))
    assert dp14 == 378
    min_qk14 = min(len(q) for q in qks14)
    assert min_qk14 <= 7

    # 3b. Theorem 2.2 (Iterative K3-Peeling) on P7^{<->}, P7^{ori}, P7_14_ori, and 150 random 3-acyclic
    P7d = build_p7_digon()
    A3_d, A1_d = {0}, {1, 2, 3}
    A2_d = set(range(14)) - A1_d - A3_d
    assert len(eval_k3_peel_iter(P7d, A1_d, A2_d, A3_d)) == 4 <= 7

    P7o = build_p7_ori()
    A3_o, A1_o = {0}, {1, 2, 3, 14}
    A2_o = set(range(15)) - A1_o - A3_o
    assert len(eval_k3_peel_iter(P7o, A1_o, A2_o, A3_o)) == 4 <= 7

    A3_14, A1_14 = {0}, {1, 2, 3}
    A2_14 = set(range(14)) - A1_14 - A3_14
    assert len(eval_k3_peel_iter(G14, A1_14, A2_14, A3_14)) <= 7

    rng = random.Random(3030)
    tested = 0
    for _ in range(250):
        n = rng.randint(6, 16)
        m1 = rng.randint(1, n - 2)
        m2 = rng.randint(1, n - m1 - 1)
        A = [set(range(0, m1)), set(range(m1, m1 + m2)), set(range(m1 + m2, n))]
        D = Digraph(n)
        bounds = [(0, m1), (m1, m1 + m2), (m1 + m2, n)]
        for lo, hi in bounds:
            for i in range(lo, hi):
                for j in range(i + 1, hi):
                    if rng.random() < 0.35:
                        D.add_arc(i, j)
        for c1 in range(3):
            for c2 in range(c1 + 1, 3):
                for i in range(*bounds[c1]):
                    for j in range(*bounds[c2]):
                        r = rng.random()
                        if r < 0.3:
                            D.add_arc(i, j)
                            if rng.random() < 0.25:
                                D.add_arc(j, i)
                        elif r < 0.6:
                            D.add_arc(j, i)
        if not D.is_source_free():
            continue
        tested += 1
        b = min(
            len(eval_k3_peel_iter(D, A[0], A[1], A[2])),
            len(eval_k3_peel_iter(D, A[1], A[2], A[0])),
            len(eval_k3_peel_iter(D, A[2], A[0], A[1])),
        )
        assert b <= n // 2

    print(f"[PASS] Suite 3: General 3-Acyclic (P7_14_ori n=14 ori SC true_case1=0, 378 disj pairs; "
          f"Thm 2.2 Iter K3-Peel valid & <= floor(n/2) on P7^{{<->}}, P7^{{ori}}, P7_14_ori, "
          f"and {tested}/{tested} random 3-acyclic digraphs)")


if __name__ == "__main__":
    suite1_audit_l148()
    suite2_almost2okp()
    suite3_3acyclic()
    print("ALL EXACT CHECKS PASSED (exit 0).")
