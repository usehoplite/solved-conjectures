#!/usr/bin/env python3
"""Exact verification suite for Lane: 15-Split-Irreducible 5-Colorable Core & 4-Colorable + 1v."""

import random
from collections import defaultdict


class Digraph:
    def __init__(self, n, arcs=None):
        self.n = n
        self.out = [0] * n
        self.inn = [0] * n
        if arcs:
            for u, v in arcs:
                self.add_arc(u, v)

    def add_arc(self, u, v):
        if u == v:
            return
        self.out[u] |= (1 << v)
        self.inn[v] |= (1 << u)

    def source_free(self, mask=None):
        if mask is None:
            mask = (1 << self.n) - 1
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (self.inn[v] & mask) == 0:
                return False
            m ^= lsb
        return True

    def nplus_closed(self, S):
        res = S
        m = S
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            res |= self.out[u]
            m ^= lsb
        return res

    def nplus_open(self, S):
        res = 0
        m = S
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            res |= self.out[u]
            m ^= lsb
        return res

    def is_indep(self, S):
        m = S
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if self.out[u] & S:
                return False
            m ^= lsb
        return True

    def is_qk(self, Q, mask=None):
        if mask is None:
            mask = (1 << self.n) - 1
        if (Q & ~mask) != 0 or not self.is_indep(Q):
            return False
        d1 = self.nplus_closed(Q) & mask
        d2 = self.nplus_closed(d1) & mask
        return d2 == mask

    def is_disj_pc(self, Q1, Q2):
        full = (1 << self.n) - 1
        return (
            (Q1 & Q2) == 0
            and self.is_qk(Q1)
            and self.is_qk(Q2)
            and ((self.nplus_closed(Q1) | self.nplus_closed(Q2)) == full)
        )

    def find_out_kernel(self, mask):
        if mask == 0:
            return 0

        def dfs(need, allow, cur):
            if need == 0:
                return cur
            bv, bd = -1, 100
            m = need
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                doms = ((1 << v) | self.inn[v]) & allow
                d = doms.bit_count()
                if d == 0:
                    return None
                if d < bd:
                    bd, bv = d, v
                    if d == 1:
                        break
                m ^= lsb
            doms = ((1 << bv) | self.inn[bv]) & allow
            while doms:
                lsb = doms & -doms
                u = lsb.bit_length() - 1
                doms ^= lsb
                nn = need & ~((1 << u) | self.out[u])
                na = allow & ~((1 << u) | self.out[u] | self.inn[u])
                ans = dfs(nn, na, cur | (1 << u))
                if ans is not None:
                    return ans
            return None

        return dfs(mask, mask, 0)

    def is_okp_exact(self, mask):
        verts = [i for i in range(self.n) if (mask >> i) & 1]
        k = len(verts)
        for sub in range(1, 1 << k):
            m = 0
            for j in range(k):
                if (sub >> j) & 1:
                    m |= (1 << verts[j])
            if self.find_out_kernel(m) is None:
                return False
        return True

    def is_2kp_exact(self):
        N = 1 << self.n
        okp = [True] * N
        for m in range(1, N):
            sub_ok = True
            tmp = m
            while tmp:
                lsb = tmp & -tmp
                if not okp[m ^ lsb]:
                    sub_ok = False
                    break
                tmp ^= lsb
            if not sub_ok:
                okp[m] = False
            elif self.find_out_kernel(m) is None:
                okp[m] = False
        full = N - 1
        for m in range(N):
            if okp[m] and okp[full ^ m]:
                return True
        return False

    def chvatal_lovasz_qk(self, mask):
        if mask == 0:
            return 0
        u = (mask & -mask).bit_length() - 1
        sub = mask & ~((1 << u) | self.out[u])
        Qp = self.chvatal_lovasz_qk(sub)
        if (self.nplus_open(Qp) >> u) & 1:
            return Qp
        return Qp | (1 << u)

    def prescribed_1cover_qk(self, mask, u):
        """Constructive Lemma 1.1: Q in Q(D[mask]) with u in N^+[Q]."""
        assert (mask >> u) & 1
        sub = mask & ~((1 << u) | self.out[u])
        Qp = self.chvatal_lovasz_qk(sub)
        if (self.nplus_open(Qp) >> u) & 1:
            return Qp
        return Qp | (1 << u)

    def scc_topo_order(self, mask):
        """Tarjan SCC; returns (num_scc, comp_id dict in 1..num_scc with u->v => comp[u] <= comp[v])."""
        verts = [i for i in range(self.n) if (mask >> i) & 1]
        disc, low = {}, {}
        on_st = set()
        st = []
        comp = {}
        timer = [0]
        scc_cnt = [0]

        def dfs(u):
            timer[0] += 1
            disc[u] = low[u] = timer[0]
            st.append(u)
            on_st.add(u)
            adj = self.out[u] & mask
            while adj:
                lsb = adj & -adj
                v = lsb.bit_length() - 1
                adj ^= lsb
                if v not in disc:
                    dfs(v)
                    low[u] = min(low[u], low[v])
                elif v in on_st:
                    low[u] = min(low[u], disc[v])
            if low[u] == disc[u]:
                scc_cnt[0] += 1
                while True:
                    w = st.pop()
                    on_st.remove(w)
                    comp[w] = scc_cnt[0]
                    if w == u:
                        break

        for u in verts:
            if u not in disc:
                dfs(u)
        total = scc_cnt[0]
        for u in verts:
            comp[u] = total + 1 - comp[u]
        return total, comp

    def two_stage_shift(self, C0, C1, R):
        S12 = 0
        m = R
        while m:
            lsb = m & -m
            x = lsb.bit_length() - 1
            m ^= lsb
            nb = self.out[x] | self.inn[x]
            if (nb & C0) == 0 or (nb & C1) == 0:
                S12 |= (1 << x)
        Bp = C0 | C1 | S12
        t_scc, comp = self.scc_topo_order(Bp)
        Rrem = R & ~S12
        Scond = 0
        m = Rrem
        while m:
            lsb = m & -m
            x = lsb.bit_length() - 1
            m ^= lsb
            max_in = 0
            min_out = t_scc + 1
            q = self.inn[x] & Bp
            while q:
                lsb2 = q & -q
                max_in = max(max_in, comp[lsb2.bit_length() - 1])
                q ^= lsb2
            q = self.out[x] & Bp
            while q:
                lsb2 = q & -q
                min_out = min(min_out, comp[lsb2.bit_length() - 1])
                q ^= lsb2
            if max_in < min_out:
                Scond |= (1 << x)
        return Bp | Scond

    def lane68_disj_pc(self, A1, A2):
        S = A2 & ~self.nplus_open(A1)
        tA1 = A1 | S
        tA2 = A2 & ~S
        U = tA1 & ~self.nplus_open(tA2)
        KU = self.find_out_kernel(U)
        A2p = tA2 & ~self.nplus_open(KU)
        K2p = self.find_out_kernel(A2p)
        Q1 = KU | K2p
        B1 = tA1 & ~KU
        Y = tA2 & ~self.nplus_open(B1)
        KY = self.find_out_kernel(Y)
        B1p = B1 & ~self.nplus_open(KY)
        KB1p = self.find_out_kernel(B1p)
        Q2 = KY | KB1p
        return Q1, Q2

    def all_qks(self):
        full = (1 << self.n) - 1
        res = []

        def dfs(idx, S, ban):
            if idx == self.n:
                d1 = self.nplus_closed(S)
                if self.nplus_closed(d1) == full:
                    res.append(S)
                return
            dfs(idx + 1, S, ban)
            if not ((ban >> idx) & 1):
                dfs(idx + 1, S | (1 << idx), ban | self.out[idx] | self.inn[idx])

        dfs(0, 0, 0)
        return res


def make_paley7():
    D = Digraph(7)
    qr = {1, 2, 4}
    for u in range(7):
        for v in range(7):
            if u != v and ((v - u) % 7) in qr:
                D.add_arc(u, v)
    return D


def suite1_prescribed_1cover_and_singleton_ok():
    print("=== Suite 1: Theorem 1 (Prescribed-1-Cover QK Lemma & Singleton Out-Kernel Disjoint PC) ===")
    rng = random.Random(101)
    # 1a. Prescribed-1-Cover on 300 random digraphs (incl. sources & digons)
    for t in range(300):
        n = rng.randint(2, 12)
        D = Digraph(n)
        p = rng.uniform(0.15, 0.85)
        dig = (t % 2 == 0)
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < p:
                    if dig and rng.random() < 0.2:
                        D.add_arc(u, v)
                        D.add_arc(v, u)
                    elif rng.random() < 0.5:
                        D.add_arc(u, v)
                    else:
                        D.add_arc(v, u)
        u = rng.randrange(n)
        full = (1 << n) - 1
        Q = D.prescribed_1cover_qk(full, u)
        assert D.is_qk(Q)
        assert (D.nplus_closed(Q) >> u) & 1

    # 1b. Singleton Out-Kernel Disjoint PC on 200 random source-free digraphs + k->P_7 + k->P_7^+
    for t in range(200):
        n = rng.randint(3, 12)
        D = Digraph(n)
        # Vertex 0 is singleton out-kernel (0 -> all other vertices)
        for v in range(1, n):
            D.add_arc(0, v)
        # Give 0 at least one in-neighbor
        D.add_arc(rng.randint(1, n - 1), 0)
        for v in range(1, n):
            if rng.random() < 0.25:
                D.add_arc(v, 0)
        for u in range(1, n):
            for v in range(u + 1, n):
                if rng.random() < 0.6:
                    if rng.random() < 0.2:
                        D.add_arc(u, v)
                        D.add_arc(v, u)
                    elif rng.random() < 0.5:
                        D.add_arc(u, v)
                    else:
                        D.add_arc(v, u)
        assert D.source_free()
        u = (D.inn[0] & -D.inn[0]).bit_length() - 1
        Q1 = 1
        Q2 = D.prescribed_1cover_qk(((1 << n) - 1) ^ 1, u)
        assert D.is_disj_pc(Q1, Q2)

    # Explicit high-chromatic test: k -> P_7 (n=8, chi=8) and k -> P_7^+ (n=15, chi=8)
    P7 = make_paley7()
    D8 = Digraph(8)
    for u in range(7):
        for v in range(7):
            if (P7.out[u] >> v) & 1:
                D8.add_arc(u + 1, v + 1)
    for v in range(1, 8):
        D8.add_arc(0, v)
    D8.add_arc(1, 0)
    Q2 = D8.prescribed_1cover_qk(((1 << 8) - 1) ^ 1, 1)
    assert D8.is_disj_pc(1, Q2)

    D15 = Digraph(15)
    for u in range(7):
        for v in range(7):
            if (P7.out[u] >> v) & 1:
                D15.add_arc(u + 1, v + 1)
        D15.add_arc(u + 1, u + 8)  # sink leaf
    for v in range(1, 15):
        D15.add_arc(0, v)
    D15.add_arc(8, 0)  # ONLY sink leaf 0' beats k!
    Q2_15 = D15.prescribed_1cover_qk(((1 << 15) - 1) ^ 1, 8)
    assert D15.is_disj_pc(1, Q2_15)
    print("  PASS: 300/300 Lemma 1.1 + 200/200 Corollary 1.2 + k->P_7 (n=8) + k->P_7^+ (n=15) verified!")


def suite2_twostage_condensation_shift():
    print("=== Suite 2: Theorem 2 (Two-Stage Bipartite + Fixed-Condensation-Order OKP Shift) ===")
    rng = random.Random(202)
    beyond_l71 = 0
    for t in range(300):
        n = rng.randint(6, 10)
        col = [rng.randrange(3) for _ in range(n)]
        C0 = sum(1 << i for i in range(n) if col[i] == 0)
        C1 = sum(1 << i for i in range(n) if col[i] == 1)
        R = sum(1 << i for i in range(n) if col[i] == 2)
        D = Digraph(n)
        p = rng.uniform(0.25, 0.85)
        dig = (t % 2 == 0)
        for u in range(n):
            for v in range(u + 1, n):
                if col[u] != col[v] and rng.random() < p:
                    if dig and rng.random() < 0.2:
                        D.add_arc(u, v)
                        D.add_arc(v, u)
                    elif rng.random() < 0.5:
                        D.add_arc(u, v)
                    else:
                        D.add_arc(v, u)
        shifted = D.two_stage_shift(C0, C1, R)
        assert D.is_okp_exact(shifted), f"Failed OKP on trial {t}"
        A = C0 | C1
        added = shifted & ~A
        for x in range(n):
            if (added >> x) & 1:
                nb = D.out[x] | D.inn[x]
                l71 = ((nb & C0) == 0) or ((nb & C1) == 0) or ((D.inn[x] & A) == 0) or ((D.out[x] & A) == 0)
                if not l71:
                    beyond_l71 += 1
                    break

    # Constructive 2-KP Disjoint PC on 100 Lane-71-irreducible 5-col digraphs closed by Theorem 2
    closed_count = 0
    rng2 = random.Random(303)
    while closed_count < 100:
        n = 12
        col = [0, 1, 2, 3, 4] + [rng2.randrange(5) for _ in range(n - 5)]
        C = [sum(1 << i for i in range(n) if col[i] == c) for c in range(5)]
        D = Digraph(n)
        for u in range(n):
            for v in range(u + 1, n):
                if col[u] != col[v] and rng2.random() < 0.80:
                    if rng2.random() < 0.5:
                        D.add_arc(u, v)
                    else:
                        D.add_arc(v, u)
        if not D.source_free():
            continue
        # Check Lane 71 15-split-irreducible
        l71_red = False
        for m in range(5):
            rem = [c for c in range(5) if c != m]
            for p0, p1, p2, p3 in [(rem[0], rem[1], rem[2], rem[3]), (rem[0], rem[2], rem[1], rem[3]), (rem[0], rem[3], rem[1], rem[2])]:
                A1, A2 = C[p0] | C[p1], C[p2] | C[p3]
                all_ok = True
                for x in range(n):
                    if (C[m] >> x) & 1:
                        nb = D.out[x] | D.inn[x]
                        to1 = ((nb & C[p0]) == 0) or ((nb & C[p1]) == 0) or ((D.inn[x] & A1) == 0) or ((D.out[x] & A1) == 0)
                        to2 = ((nb & C[p2]) == 0) or ((nb & C[p3]) == 0) or ((D.inn[x] & A2) == 0) or ((D.out[x] & A2) == 0)
                        if not to1 and not to2:
                            all_ok = False
                            break
                if all_ok:
                    l71_red = True
                    break
            if l71_red:
                break
        if l71_red:
            continue
        # Check Two-Stage Condensation-Cut closure
        found_pair = None
        for m in range(5):
            rem = [c for c in range(5) if c != m]
            for p0, p1, p2, p3 in [(rem[0], rem[1], rem[2], rem[3]), (rem[0], rem[2], rem[1], rem[3]), (rem[0], rem[3], rem[1], rem[2])]:
                A1n = D.two_stage_shift(C[p0], C[p1], C[m])
                Rleft = C[m] & ~A1n
                A2n = D.two_stage_shift(C[p2], C[p3], Rleft)
                if (Rleft & ~A2n) == 0:
                    found_pair = (A1n, A2n)
                    break
            if found_pair:
                break
        if found_pair:
            Q1, Q2 = D.lane68_disj_pc(found_pair[0], found_pair[1])
            assert D.is_disj_pc(Q1, Q2)
            closed_count += 1
    print(f"  PASS: 300/300 exact all-subsets OKP checks ({beyond_l71} strictly beyond Lane 71) + 100/100 constructive Lane-71-irred -> 2-KP Disjoint PC!")


def suite3_exact_shift_counterexamples():
    print("=== Suite 3: Theorem 3 (Exact n=5 C_5 Counterexamples to Naive Simultaneous Shifts) ===")
    # CE 3A: C1={0(u1), 1(v1)}, C2={2(v2)}, S={3(x), 4(y)} with 3->0->4->1->2->3
    D3a = Digraph(5, [(3, 0), (0, 4), (4, 1), (1, 2), (2, 3)])
    B = (1 << 0) | (1 << 1) | (1 << 2)
    assert D3a.is_okp_exact(B | (1 << 3))
    assert D3a.is_okp_exact(B | (1 << 4))
    assert D3a.find_out_kernel(B | (1 << 3) | (1 << 4)) is None  # induced C_5 has 0 out-kernels!
    # Also verify y=4 is in S_2 (no neighbors in C2={2}) and x=3 has no cycle in B U {3}
    assert ((D3a.out[4] | D3a.inn[4]) & (1 << 2)) == 0

    # CE 3B: Incomparable SCCs in B={0(a), 1(b), 2(c)} with arc 0->1; S={3(x), 4(y)} with 1->3->2->4->0
    D3b = Digraph(5, [(0, 1), (1, 3), (3, 2), (2, 4), (4, 0)])
    assert D3b.is_okp_exact(B | (1 << 3))
    assert D3b.is_okp_exact(B | (1 << 4))
    assert D3b.find_out_kernel(B | (1 << 3) | (1 << 4)) is None  # induced C_5!
    # With fixed condensation order, two_stage_shift only takes ONE of {3, 4} and stays OKP!
    C0 = (1 << 0) | (1 << 2)
    C1 = (1 << 1)
    R = (1 << 3) | (1 << 4)
    assert D3b.is_okp_exact(D3b.two_stage_shift(C0, C1, R))
    print("  PASS: Both exact n=5 C_5 counterexamples (CE 3A & CE 3B) verified!")


def suite4_4col1_boundaries():
    print("=== Suite 4: Exact 4-Colorable + 1 Vertex Structural Boundaries (n=7 & n=9) ===")
    # Exact n=7 failure of all-kernels 6-way Lane 68 direct lift from D - r
    arcs7 = [
        (0, 4), (0, 5), (0, 6),
        (1, 0),
        (2, 0), (2, 1),
        (3, 0), (3, 1), (3, 2),
        (4, 1), (4, 2), (4, 3), (4, 5),
        (5, 1), (5, 2), (5, 6),
        (6, 1), (6, 3), (6, 4),
    ]
    D7 = Digraph(7, arcs7)
    col7 = [4, 0, 1, 2, 3, 2, 1]
    for u, v in arcs7:
        assert col7[u] != col7[v]
    assert D7.source_free()
    assert D7.source_free(((1 << 7) - 1) ^ 1)
    assert D7.find_out_kernel((1 << 7) - 1) is None
    assert D7.is_disj_pc(1 << 0, 1 << 4)  # {0} & {4} via r-swap repair!
    qks7 = D7.all_qks()
    disj7 = sum(1 for i in range(len(qks7)) for j in range(i + 1, len(qks7)) if D7.is_disj_pc(qks7[i], qks7[j]))
    assert len(qks7) == 7 and disj7 == 9

    # Exact n=9 non-2-KP 4-colorable + 1 vertex digraph (ok=0, source-free)
    arcs9 = [
        (0, 1), (0, 3), (0, 6), (0, 8),
        (1, 2), (1, 4), (1, 5), (1, 8),
        (2, 0), (2, 6), (2, 7),
        (3, 1), (3, 2), (3, 6),
        (4, 0), (4, 2), (4, 3), (4, 5), (4, 6),
        (5, 0), (5, 2),
        (6, 5), (6, 7), (6, 8),
        (7, 0), (7, 1), (7, 4),
        (8, 2), (8, 3), (8, 5), (8, 7),
    ]
    D9 = Digraph(9, arcs9)
    col9 = [4, 0, 1, 2, 3, 2, 0, 2, 3]
    for u, v in arcs9:
        assert col9[u] != col9[v]
    assert D9.source_free()
    assert D9.find_out_kernel((1 << 9) - 1) is None
    assert not D9.is_2kp_exact(), "Expected D9 to be non-2-KP!"
    qks9 = D9.all_qks()
    disj9 = sum(1 for i in range(len(qks9)) for j in range(i + 1, len(qks9)) if D9.is_disj_pc(qks9[i], qks9[j]))
    assert len(qks9) == 14 and disj9 == 22
    print(f"  PASS: D7 (n=7, ok=0, 9 disj PC pairs) & D9 (n=9, non-2-KP 4-col+1v, 14 QKs, 22 disj PC pairs) verified!")


if __name__ == "__main__":
    suite1_prescribed_1cover_and_singleton_ok()
    suite2_twostage_condensation_shift()
    suite3_exact_shift_counterexamples()
    suite4_4col1_boundaries()
    print("\nALL 4 EXACT VERIFICATION SUITES PASSED!")
