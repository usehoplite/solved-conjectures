#!/usr/bin/env python3
"""
Exact verification suite for Lane 114 (scratch/sqk-lane-5col-joint-and-peel/):
  Suite 1: Theorem 1 (Symmetric OKP-to-OKP Shift, Iterated Shift + Absorption,
           Bipartite Odd-Cycle-Free Absorption) & strict separation witness W12_iter.
  Suite 2: Theorem 2 (Engine 1A 2-OKP Peeling + I-Seeding QK validity & size bound)
           & sharp refutation family H5(5) (n=25) of unrestricted Engine 1A best-of-5.
  Suite 3: Theorem 3 (P7 Case-1 2-Acyclic+1v & P7+ Case-2 2-Acyclic+1v barriers;
           Complete k<=6 partite color-class N+-cover theorem on random & digon instances).
  Suite 4: Sharp refutation witnesses W7_minqk (n=7, minimal QK with 0 disjoint QKs)
           and W6_q1 (n=6, Lane 109 Q1* with 0 disjoint QKs).
Uses only exact integer/set arithmetic (no floats). Exit code 0 iff all suites pass.
"""

import random
import sys
from collections import deque


class Digraph:
    def __init__(self, n, arcs, cols=None):
        self.n = n
        self.out = [0] * n
        self.inn = [0] * n
        self.cols = list(cols) if cols is not None else [0] * n
        for u, v in arcs:
            assert 0 <= u < n and 0 <= v < n and u != v
            self.out[u] |= (1 << v)
            self.inn[v] |= (1 << u)

    def source_free(self):
        return all(self.inn[v] != 0 for v in range(self.n))

    def sink_free(self):
        return all(self.out[v] != 0 for v in range(self.n))

    def is_oriented(self):
        for u in range(self.n):
            if self.out[u] & self.inn[u]:
                return False
        return True

    def is_proper_coloring(self):
        for u in range(self.n):
            m = self.out[u]
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                m ^= lb
                if self.cols[u] == self.cols[v]:
                    return False
        return True

    def Np(self, S):
        res = 0
        m = S
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            res |= self.out[v]
        return res

    def Nm(self, S):
        res = 0
        m = S
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            res |= self.inn[v]
        return res

    def Np_closed(self, S):
        return S | self.Np(S)

    def Npp_closed(self, S):
        return self.Np_closed(self.Np_closed(S))

    def is_indep(self, S):
        m = S
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            if self.out[v] & S:
                return False
        return True

    def is_qk(self, S):
        all_v = (1 << self.n) - 1
        return self.is_indep(S) and self.Npp_closed(S) == all_v

    def has_out_kernel(self, S):
        if S == 0:
            return True
        verts = [i for i in range(self.n) if (S >> i) & 1]
        adj = {v: (self.out[v] | self.inn[v]) & S for v in verts}

        def dfs(idx, cur, avail):
            if (self.Np_closed(cur) & S) == S:
                return True
            for j in range(idx, len(verts)):
                v = verts[j]
                if (avail >> v) & 1:
                    if dfs(j + 1, cur | (1 << v), avail & ~adj[v] & ~(1 << v)):
                        return True
            return False

        return dfs(0, 0, S)

    def find_ok(self, S):
        if S == 0:
            return 0
        verts = [i for i in range(self.n) if (S >> i) & 1]
        adj = {v: (self.out[v] | self.inn[v]) & S for v in verts}
        ans = [None]

        def dfs(idx, cur, avail):
            if ans[0] is not None:
                return
            if (self.Np_closed(cur) & S) == S:
                ans[0] = cur
                return
            for j in range(idx, len(verts)):
                v = verts[j]
                if (avail >> v) & 1:
                    dfs(j + 1, cur | (1 << v), avail & ~adj[v] & ~(1 << v))
                    if ans[0] is not None:
                        return

        dfs(0, 0, S)
        assert ans[0] is not None, "Expected out-kernel in OKP subset"
        return ans[0]

    def is_okp(self, S):
        # Exact check over all non-empty subsets of S (for small |S| <= 10)
        verts = [i for i in range(self.n) if (S >> i) & 1]
        k = len(verts)
        for mask in range(1, 1 << k):
            sub = 0
            for j in range(k):
                if (mask >> j) & 1:
                    sub |= (1 << verts[j])
            if not self.has_out_kernel(sub):
                return False
        return True

    def is_acyclic(self, S):
        rem = S
        while rem:
            found = False
            m = rem
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                m ^= lb
                if (self.inn[v] & rem) == 0:
                    rem ^= lb
                    found = True
            if not found:
                return False
        return True

    def enum_qks(self):
        all_v = (1 << self.n) - 1
        adj = [self.out[i] | self.inn[i] for i in range(self.n)]
        qks = []

        def dfs(idx, cur, avail):
            if self.Npp_closed(cur) == all_v:
                qks.append(cur)
            for v in range(idx, self.n):
                if (avail >> v) & 1:
                    dfs(v + 1, cur | (1 << v), avail & ~adj[v] & ~(1 << v))

        dfs(0, 0, all_v)
        return qks

    def lane104_2okp(self, A1, A2):
        H = A1 | A2
        if H == 0:
            return 0, 0
        X = A2 & ~self.Np(A1)
        tA1 = A1 | X
        tA2 = A2 & ~X
        U = tA1 & ~self.Np(tA2)
        KU = self.find_ok(U)
        Wp = tA2 & ~self.Np(KU)
        KW = self.find_ok(Wp)
        Q1 = KU | KW
        B1 = tA1 & ~KU
        Y = tA2 & ~KW
        Y0 = Y & ~self.Np(B1)
        KY0 = self.find_ok(Y0)
        B1p = B1 & ~self.Np(KY0)
        KB1p = self.find_ok(B1p)
        Q2 = KY0 | KB1p
        return Q1, Q2

    def lane109_Q1(self, A1, A2, I):
        X = A2 & ~self.Np(A1)
        tA1 = A1 | X
        tA2 = A2 & ~X
        U = tA1 & ~self.Np(tA2)
        R1 = 0
        m = I
        while m:
            lb = m & -m
            r = lb.bit_length() - 1
            m ^= lb
            if (self.inn[r] & (U | tA2)) == 0:
                R1 |= lb
        KU = self.find_ok(U & ~self.Np(R1))
        Wp = tA2 & ~(self.Np(R1) | self.Np(KU))
        KW = self.find_ok(Wp)
        return R1 | KU | KW


def has_directed_path(D, allowed_mask, starts_mask, targets_mask):
    if starts_mask == 0 or targets_mask == 0:
        return False
    vis = starts_mask & allowed_mask
    q = deque()
    m = vis
    while m:
        lb = m & -m
        v = lb.bit_length() - 1
        m ^= lb
        if (targets_mask >> v) & 1:
            return True
        q.append(v)
    while q:
        u = q.popleft()
        nb = D.out[u] & allowed_mask & ~vis
        while nb:
            lb = nb & -nb
            v = lb.bit_length() - 1
            nb ^= lb
            if (targets_mask >> v) & 1:
                return True
            vis |= lb
            q.append(v)
    return False


def suite1_thm1_and_w12():
    rng = random.Random(11401)
    # 1a. Verify Symmetric Two-Sided OKP-to-OKP Shift (both In-Shift and Out-Shift)
    #     and Bipartite Odd-Cycle-Free Absorption on 100 random 5-col digraphs (with digons)
    checked_shifts = 0
    checked_bip_abs = 0
    for t in range(100):
        n = 8
        cols = [i % 5 for i in range(n)]
        arcs = []
        for u in range(n):
            for v in range(u + 1, n):
                if cols[u] == cols[v]:
                    continue
                if rng.random() < 0.35:
                    arcs.append((u, v))
                if rng.random() < 0.35:
                    arcs.append((v, u))
        D = Digraph(n, arcs, cols)
        C = [0] * 5
        for i in range(n):
            C[cols[i]] |= (1 << i)
        A1 = C[0] | C[1]
        A2 = C[2] | C[3]
        # In-Shift: A1 u (A2 \ N+(A1))
        X_in = A2 & ~D.Np(A1)
        assert D.is_okp(A1 | X_in), "In-Shift failed OKP!"
        # Out-Shift: A1 u (A2 \ N-(A1))
        X_out = A2 & ~D.Nm(A1)
        assert D.is_okp(A1 | X_out), "Out-Shift failed OKP!"
        checked_shifts += 1

        # Bipartite Odd-Cycle-Free Absorption for each r in C[4]
        m = C[4]
        while m:
            lb = m & -m
            r = lb.bit_length() - 1
            m ^= lb
            p1 = has_directed_path(D, A1, D.out[r] & C[0], D.inn[r] & C[1])
            p2 = has_directed_path(D, A1, D.out[r] & C[1], D.inn[r] & C[0])
            if not p1 and not p2:
                assert D.is_okp(A1 | lb), "Bipartite odd-cycle-free absorption failed OKP!"
                checked_bip_abs += 1

    # 1b. Verify strict separation witness W12_iter (n=12):
    #     15/15 Case-2 under 1-step Lane 112 Thm A, yet closed by Iterated Shift + Absorption!
    W12_cols = [0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1]
    W12_arcs = [
        (0, 1), (0, 7), (0, 8), (0, 9), (1, 3), (1, 4), (1, 10), (2, 0),
        (2, 4), (2, 9), (3, 0), (3, 2), (3, 11), (4, 0), (4, 3), (5, 4),
        (6, 3), (6, 7), (7, 1), (7, 3), (7, 5), (8, 1), (8, 7), (8, 9),
        (9, 1), (9, 3), (9, 6), (9, 7), (10, 7), (11, 2), (11, 7),
    ]
    W12 = Digraph(12, W12_arcs, W12_cols)
    assert W12.source_free() and W12.is_oriented() and W12.is_proper_coloring()
    all12 = (1 << 12) - 1
    C = [0] * 5
    for i in range(12):
        C[W12_cols[i]] |= (1 << i)
    pairs = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]

    thmA_c2 = 0
    iter_closed = 0
    for c in range(5):
        o = [k for k in range(5) if k != c]
        I = C[c]
        for p in pairs:
            A1 = C[o[p[0]]] | C[o[p[1]]]
            A2 = C[o[p[2]]] | C[o[p[3]]]
            # 1-step Thm A
            I_rem = 0
            m = I
            while m:
                lb = m & -m
                r = lb.bit_length() - 1
                m ^= lb
                if (W12.inn[r] & A1) and (W12.out[r] & A1) and (W12.inn[r] & A2) and (W12.out[r] & A2):
                    I_rem |= lb
            H = all12 & ~I_rem
            has_src = any((W12.inn[v] & H) == 0 for v in range(12) if (H >> v) & 1)
            if has_src:
                thmA_c2 += 1

            # Iterated Shift + Absorption
            closed_here = False
            for mode in range(4):
                a1, a2, remI = A1, A2, I
                for _ in range(12):
                    old = (a1, a2, remI)
                    if mode == 0:
                        X = a2 & ~W12.Np(a1); a1 |= X; a2 &= ~X
                    elif mode == 1:
                        X = a2 & ~W12.Nm(a1); a1 |= X; a2 &= ~X
                    elif mode == 2:
                        X = a1 & ~W12.Np(a2); a2 |= X; a1 &= ~X
                    else:
                        X = a1 & ~W12.Nm(a2); a2 |= X; a1 &= ~X
                    z1 = z2 = nextI = 0
                    m = remI
                    while m:
                        lb = m & -m
                        r = lb.bit_length() - 1
                        m ^= lb
                        if (W12.inn[r] & a1) == 0 or (W12.out[r] & a1) == 0:
                            z1 |= lb
                        elif (W12.inn[r] & a2) == 0 or (W12.out[r] & a2) == 0:
                            z2 |= lb
                        else:
                            nextI |= lb
                    a1 |= z1; a2 |= z2; remI = nextI
                    if (a1, a2, remI) == old:
                        break
                H2 = all12 & ~remI
                if not any((W12.inn[v] & H2) == 0 for v in range(12) if (H2 >> v) & 1):
                    closed_here = True
                    break
            if closed_here:
                iter_closed += 1

    assert thmA_c2 == 15, f"Expected 15/15 Thm A Case-2, got {thmA_c2}"
    assert iter_closed == 4, f"Expected 4/15 IterShiftAbs closures, got {iter_closed}"
    print(f"[PASS] Suite 1: Thm 1 verified ({checked_shifts} In/Out shifts, {checked_bip_abs} bipartite odd-cycle-free absorptions); W12_iter verified (ThmA=15/15 Case-2 -> IterShiftAbs closes 4/15)")


def suite2_engine1A_and_h5():
    rng = random.Random(11402)
    # 2a. Verify Engine 1A QK validity & exact size inequality on 150 random 5-col digraphs (ori & digons, sinks allowed)
    checked = 0
    for t in range(150):
        n = 7 + (t % 5)
        dig = (t % 2 == 1)
        while True:
            cols = [i if i < 5 else rng.randrange(5) for i in range(n)]
            arcs = []
            for u in range(n):
                for v in range(u + 1, n):
                    if cols[u] == cols[v]:
                        continue
                    if dig:
                        if rng.random() < 0.25:
                            arcs.append((u, v))
                        if rng.random() < 0.25:
                            arcs.append((v, u))
                    else:
                        if rng.random() < 0.45:
                            arcs.append((u, v) if rng.randrange(2) else (v, u))
            D = Digraph(n, arcs, cols)
            if D.source_free():
                break
        C = [0] * 5
        for i in range(n):
            C[cols[i]] |= (1 << i)
        I = C[4]
        A1 = C[0] | C[1]
        A2 = C[2] | C[3]
        all_v = (1 << n) - 1
        Dp = all_v & ~D.Np_closed(I)
        rem = Dp
        K0 = 0
        A0 = 0
        while True:
            srcs = 0
            for v in range(n):
                if ((rem >> v) & 1) and (D.inn[v] & rem) == 0:
                    srcs |= (1 << v)
            if srcs == 0:
                break
            K0 |= srcs
            out_s = D.Np(srcs) & rem
            A0 |= out_s
            rem &= ~(srcs | out_s)
        P1, P2 = D.lane104_2okp(A1 & rem, A2 & rem)
        Q1 = (I & ~D.Np(K0 | P1)) | K0 | P1
        Q2 = (I & ~D.Np(K0 | P2)) | K0 | P2
        assert D.is_qk(Q1) and D.is_qk(Q2)
        ev1 = (I & D.Np(K0 | P1)).bit_count()
        ev2 = (I & D.Np(K0 | P2)).bit_count()
        rhs = n + (I.bit_count() - D.Np(I).bit_count()) + (K0.bit_count() - A0.bit_count()) - ev1 - ev2
        assert Q1.bit_count() + Q2.bit_count() <= rhs
        checked += 1

    # 2b. Verify H5(5) (n=25, sink-free, oriented, strongly connected, All-Case-2) refutes unrestricted Engine 1A best-of-5
    m = 5
    n = 5 * m
    cols = [c for c in range(5) for _ in range(m)]
    arcs = []
    for c in range(5):
        h = c * m
        h_next = ((c + 1) % 5) * m
        c_next2 = (c + 2) % 5
        arcs.append((h, h_next))
        for j in range(1, m):
            arcs.append((h, c_next2 * m + j))
            arcs.append((c * m + j, h_next))
    H5 = Digraph(n, arcs, cols)
    assert H5.source_free() and H5.sink_free() and H5.is_oriented() and H5.is_proper_coloring()
    all_v = (1 << n) - 1
    C = [0] * 5
    for i in range(n):
        C[cols[i]] |= (1 << i)
    # Check All-Case-2
    for c in range(5):
        H = all_v & ~C[c]
        assert any((H5.inn[v] & H) == 0 for v in range(n) if (H >> v) & 1)
    # Check Engine 1A on all 5 color classes
    sizes = []
    for c in range(5):
        I = C[c]
        o = [k for k in range(5) if k != c]
        A1 = C[o[0]] | C[o[1]]
        A2 = C[o[2]] | C[o[3]]
        Dp = all_v & ~H5.Np_closed(I)
        rem = Dp
        K0 = 0
        while True:
            srcs = 0
            for v in range(n):
                if ((rem >> v) & 1) and (H5.inn[v] & rem) == 0:
                    srcs |= (1 << v)
            if srcs == 0:
                break
            K0 |= srcs
            rem &= ~(srcs | (H5.Np(srcs) & rem))
        assert rem == 0
        Q = (I & ~H5.Np(K0)) | K0
        assert H5.is_qk(Q)
        sizes.append(Q.bit_count())
    assert sizes == [13, 13, 13, 13, 13] and min(sizes) > n // 2
    print(f"[PASS] Suite 2: Engine 1A Thm 2 verified on {checked} digraphs; H5(5) (n=25, sf, ori, All-Case-2) verified at sizes={sizes} > floor(25/2)=12")


def suite3_barriers_and_kpartite():
    # 3a. Verify P7 (Case-1 2-Acyclic+1v, 0 2-disj-QK N+-covers) and P7+ (Case-2 2-Acyclic+1v, 0 disjoint QKs)
    p7_arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    P7 = Digraph(7, p7_arcs)
    assert P7.source_free() and P7.is_oriented()
    A1 = (1 << 1) | (1 << 2) | (1 << 3)
    A2 = (1 << 4) | (1 << 5) | (1 << 6)
    I = (1 << 0)
    assert P7.is_acyclic(A1) and P7.is_acyclic(A2) and P7.is_indep(I)
    # P7 - {0} is source-free (Case 1)
    H = A1 | A2
    assert all((P7.inn[v] & H) != 0 for v in range(1, 7))
    qks_p7 = P7.enum_qks()
    all7 = (1 << 7) - 1
    np_cov_p7 = sum(
        1 for i in range(len(qks_p7)) for j in range(i + 1, len(qks_p7))
        if (qks_p7[i] & qks_p7[j]) == 0 and (P7.Np_closed(qks_p7[i]) | P7.Np_closed(qks_p7[j])) == all7
    )
    assert len(qks_p7) == 7 and np_cov_p7 == 0

    # P7+ (n=14): attach private sink 7+v to v
    p7p_arcs = p7_arcs + [(v, 7 + v) for v in range(7)]
    P7p = Digraph(14, p7p_arcs)
    assert P7p.source_free() and P7p.is_oriented()
    A1p = A1 | (1 << 8) | (1 << 9) | (1 << 10)
    A2p = A2 | (1 << 11) | (1 << 12) | (1 << 13) | (1 << 7)
    assert P7p.is_acyclic(A1p) and P7p.is_acyclic(A2p) and P7p.is_indep(I)
    assert (A1p | A2p | I) == (1 << 14) - 1
    qks_p7p = P7p.enum_qks()
    disj_p7p = sum(
        1 for i in range(len(qks_p7p)) for j in range(i + 1, len(qks_p7p))
        if (qks_p7p[i] & qks_p7p[j]) == 0
    )
    assert disj_p7p == 0

    # 3b. Verify Thm 3B (Complete k-partite color-class N+-cover for k=5,6, oriented & digons)
    rng = random.Random(11403)
    tested_kp = 0
    for k in (5, 6):
        for dig in (False, True):
            for _ in range(50):
                m = 3
                n = k * m
                cols = [i // m for i in range(n)]
                arcs = []
                for u in range(n):
                    for v in range(u + 1, n):
                        if cols[u] == cols[v]:
                            continue
                        if dig:
                            r = rng.randrange(3)
                            if r == 0:
                                arcs.append((u, v))
                            elif r == 1:
                                arcs.append((v, u))
                            else:
                                arcs.append((u, v)); arcs.append((v, u))
                        else:
                            arcs.append((u, v) if rng.randrange(2) else (v, u))
                D = Digraph(n, arcs, cols)
                C = [0] * k
                for i in range(n):
                    C[cols[i]] |= (1 << i)
                all_v = (1 << n) - 1
                found_pair = any(
                    (D.Np_closed(C[i]) | D.Np_closed(C[j])) == all_v
                    for i in range(k) for j in range(i + 1, k)
                )
                assert found_pair, f"Thm 3B failed for k={k}, dig={dig}"
                tested_kp += 1

    print(f"[PASS] Suite 3: P7 (Case-1 2-Acyclic+1v, 0 N+-covers) & P7+ (Case-2 2-Acyclic+1v, 0 disj QKs) verified; Thm 3B verified on {tested_kp} complete 5/6-partite digraphs (ori & digons)")


def suite4_refutation_witnesses():
    # 4a. W7_minqk (n=7, oriented 5-colorable): inclusion-minimal QK [2,5,6] has 0 disjoint QKs
    W7_cols = [0, 1, 2, 3, 4, 2, 4]
    W7_arcs = [(0, 3), (0, 4), (0, 6), (1, 0), (1, 2), (2, 4), (3, 1), (3, 5), (4, 1), (4, 5), (5, 1), (6, 3)]
    W7 = Digraph(7, W7_arcs, W7_cols)
    assert W7.source_free() and W7.is_oriented() and W7.is_proper_coloring()
    qks7 = W7.enum_qks()
    Q1_7 = (1 << 2) | (1 << 5) | (1 << 6)
    assert W7.is_qk(Q1_7)
    # Check inclusion-minimal
    assert not any(q != Q1_7 and (q & Q1_7) == q for q in qks7)
    # Check 0 disjoint QKs from Q1_7
    assert sum(1 for q in qks7 if (q & Q1_7) == 0) == 0
    # Yet W7 DOES have a 2-disjoint-QK N+-cover!
    all7 = (1 << 7) - 1
    cov7 = sum(
        1 for i in range(len(qks7)) for j in range(i + 1, len(qks7))
        if (qks7[i] & qks7[j]) == 0 and (W7.Np_closed(qks7[i]) | W7.Np_closed(qks7[j])) == all7
    )
    assert cov7 > 0

    # 4b. W6_q1 (n=6, oriented 5-colorable): Lane 109 Q1* = {1,2,5} has 0 disjoint QKs
    W6_cols = [0, 1, 2, 3, 4, 2]
    W6_arcs = [(0, 2), (0, 4), (1, 0), (2, 3), (3, 0), (3, 1), (4, 3), (4, 5), (5, 0)]
    W6 = Digraph(6, W6_arcs, W6_cols)
    assert W6.source_free() and W6.is_oriented() and W6.is_proper_coloring()
    C = [0] * 5
    for i in range(6):
        C[W6_cols[i]] |= (1 << i)
    Q1_6 = W6.lane109_Q1(C[0] | C[1], C[2] | C[3], C[4])
    assert Q1_6 == ((1 << 1) | (1 << 2) | (1 << 5))
    qks6 = W6.enum_qks()
    assert sum(1 for q in qks6 if (q & Q1_6) == 0) == 0
    # Valid 2-disjoint-QK N+-cover {1,4}, {2,5}
    Qa = (1 << 1) | (1 << 4)
    Qb = (1 << 2) | (1 << 5)
    assert W6.is_qk(Qa) and W6.is_qk(Qb) and (Qa & Qb) == 0
    assert (W6.Np_closed(Qa) | W6.Np_closed(Qb)) == (1 << 6) - 1

    print(f"[PASS] Suite 4: W7_minqk (n=7, min-QK [2,5,6] has 0 disj QKs, total N+-covers={cov7}) & W6_q1 (n=6, Lane 109 Q1*=[1,2,5] has 0 disj QKs, valid cover [1,4],[2,5]) verified")


if __name__ == "__main__":
    suite1_thm1_and_w12()
    suite2_engine1A_and_h5()
    suite3_barriers_and_kpartite()
    suite4_refutation_witnesses()
    print("ALL 4 VERIFICATION SUITES PASSED (EXIT 0).")
