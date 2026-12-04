#!/usr/bin/env python3
"""Exact integer/Fraction verifier for Lane 78:
- Target 1: Universal OKP-Prescribed-1-Cover QK Lemma, Sharp |K|<=2 Out-Kernel Disjoint PC,
            Exact n=6 |K|=3 'Q2 disj from K' sharpness, and Complete Refutation of
            Out-Kernel Two Disjoint QKs (digons n=14 P_7^{<->}, oriented n=42 (P_7[C_3])^sigma).
- Target 2: Exact P_7^+ (n=14) 2-Acyclic + 1 Vertex 0-Disjoint-QK refutation,
            10-line Asymmetric 3-OKP Disjoint Pair-Covering Theorem (4-col+1v, 5-col, 6-col, Bip+Acyc+IS),
            exact n=9 all6_in_2b obstruction, and 2-line Universal Single-Vertex Avoidance Lemma.
"""
import random
from fractions import Fraction


class Digraph:
    def __init__(self, n, arcs=None):
        self.n = n
        self.out = [0] * n
        self.inp = [0] * n
        if arcs:
            for u, v in arcs:
                self.add_arc(u, v)

    def add_arc(self, u, v):
        assert u != v, f"Loop ({u},{v}) not allowed"
        self.out[u] |= (1 << v)
        self.inp[v] |= (1 << u)

    def is_oriented(self):
        return all((self.out[i] & self.inp[i]) == 0 for i in range(self.n))

    def source_free(self):
        return all(self.inp[i] != 0 for i in range(self.n))

    def is_is(self, mask):
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if self.out[u] & mask:
                return False
            m ^= lsb
        return True

    def out_of_set(self, mask):
        res = 0
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            res |= self.out[u]
            m ^= lsb
        return res

    def nplus_closed(self, mask):
        return mask | self.out_of_set(mask)

    def is_ok(self, mask, subset=None):
        if subset is None:
            subset = (1 << self.n) - 1
        return (mask & ~subset) == 0 and self.is_is(mask) and (self.nplus_closed(mask) & subset) == subset

    def is_qk(self, mask, subset=None):
        if subset is None:
            subset = (1 << self.n) - 1
        if (mask & ~subset) != 0 or not self.is_is(mask):
            return False
        c1 = self.nplus_closed(mask) & subset
        c2 = self.nplus_closed(c1) & subset
        return c2 == subset

    def find_qk_subset(self, subset):
        if subset == 0:
            return 0
        lsb = subset & -subset
        v = lsb.bit_length() - 1
        rem = subset & ~(self.out[v] | (1 << v))
        q = self.find_qk_subset(rem)
        if (self.out_of_set(q) & (1 << v)) == 0:
            q |= (1 << v)
        return q

    def find_ok_subset(self, subset):
        vs = [i for i in range(self.n) if (subset >> i) & 1]
        m = len(vs)
        ans = None

        def dfs(idx, cur, ban):
            nonlocal ans
            if ans is not None:
                return
            if idx == m:
                if (self.nplus_closed(cur) & subset) == subset:
                    ans = cur
                return
            v = vs[idx]
            if not ((ban >> v) & 1):
                dfs(idx + 1, cur | (1 << v), ban | self.out[v] | self.inp[v] | (1 << v))
            dfs(idx + 1, cur, ban)

        dfs(0, 0, 0)
        return ans

    def enum_all_qks(self):
        qks = []

        def dfs(idx, cur, ban):
            if idx == self.n:
                if self.is_qk(cur):
                    qks.append(cur)
                return
            dfs(idx + 1, cur, ban)
            if not ((ban >> idx) & 1):
                dfs(idx + 1, cur | (1 << idx), ban | self.out[idx] | self.inp[idx] | (1 << idx))

        dfs(0, 0, 0)
        return qks

    def is_acyclic(self, subset):
        vs = [i for i in range(self.n) if (subset >> i) & 1]
        indeg = {v: (self.inp[v] & subset).bit_count() for v in vs}
        q = [v for v in vs if indeg[v] == 0]
        seen = 0
        while q:
            u = q.pop()
            seen += 1
            for v in vs:
                if (self.out[u] >> v) & 1:
                    indeg[v] -= 1
                    if indeg[v] == 0:
                        q.append(v)
        return seen == len(vs)


def okp_prescribed_1cover(D, S):
    """5-line Universal OKP-Prescribed-1-Cover QK Lemma."""
    full = (1 << D.n) - 1
    H_star = full & ~D.nplus_closed(S)
    Q_star = D.find_qk_subset(H_star)
    S_prime = S & ~D.out_of_set(Q_star)
    K_prime = D.find_ok_subset(S_prime)
    assert K_prime is not None, "S must be OKP"
    Q = Q_star | K_prime
    assert D.is_qk(Q), "Constructed Q is not a QK"
    assert (D.nplus_closed(Q) & S) == S, "Constructed Q failed to 1-cover S"
    return Q


def suite1_okp_1cover_and_k2():
    rng = random.Random(202601)
    # 1a. Universal OKP-Prescribed-1-Cover QK Lemma on 300 random digraphs (incl. digons & sources)
    for t in range(300):
        n = rng.randint(4, 11)
        digons = (t % 2 == 0)
        D = Digraph(n)
        # Make S an OKP subset: either |S|<=2, independent, bipartite, or acyclic
        mode = t % 4
        if mode == 0:
            k = rng.randint(1, 2)
            S = (1 << k) - 1
        elif mode == 1:
            k = rng.randint(1, n - 1)
            S = (1 << k) - 1
        elif mode == 2:
            k = rng.randint(2, n - 1)
            S = (1 << k) - 1
        else:
            k = rng.randint(2, n - 1)
            S = (1 << k) - 1

        for i in range(n):
            for j in range(i + 1, n):
                in_S = (i < k and j < k)
                if in_S:
                    if mode == 1:
                        continue  # independent
                    elif mode == 2:
                        if (i % 2) == (j % 2):
                            continue  # bipartite
                    elif mode == 3:
                        if rng.random() < 0.6:
                            D.add_arc(i, j)  # acyclic
                        continue
                if digons:
                    if rng.random() < 0.35:
                        D.add_arc(i, j)
                    if rng.random() < 0.35:
                        D.add_arc(j, i)
                else:
                    if rng.random() < 0.6:
                        if rng.random() < 0.5:
                            D.add_arc(i, j)
                        else:
                            D.add_arc(j, i)
        okp_prescribed_1cover(D, S)

    # 1b. Sharp |K|<=2 Out-Kernel Disjoint Pair-Covering on 200 random source-free digraphs
    checked_k2 = 0
    for t in range(400):
        n = rng.randint(4, 11)
        digons = (t % 2 == 0)
        b = n - 2
        D = Digraph(n)
        for i in range(b):
            for j in range(i + 1, b):
                if digons:
                    if rng.random() < 0.4:
                        D.add_arc(i, j)
                    if rng.random() < 0.4:
                        D.add_arc(j, i)
                else:
                    if rng.random() < 0.7:
                        D.add_arc(i, j) if rng.random() < 0.5 else D.add_arc(j, i)
        # K = {b, b+1}
        D.add_arc(rng.randrange(b), b)
        D.add_arc(rng.randrange(b), b + 1)
        for j in range(b):
            x = b + rng.randrange(2)
            if not digons and ((D.out[j] >> x) & 1):
                x = (2 * b + 1) - x
                if (D.out[j] >> x) & 1:
                    continue
            D.add_arc(x, j)
        K = (1 << b) | (1 << (b + 1))
        if not D.source_free() or not D.is_ok(K):
            continue
        # Construct Q2 in D - K using OKP-Prescribed-1-Cover on {u1, u2}
        u1 = (D.inp[b] & -D.inp[b]).bit_length() - 1
        u2 = (D.inp[b + 1] & -D.inp[b + 1]).bit_length() - 1
        # Build subdigraph H = D - K
        H = Digraph(b)
        for i in range(b):
            for j in range(b):
                if (D.out[i] >> j) & 1:
                    H.add_arc(i, j)
        Q2 = okp_prescribed_1cover(H, (1 << u1) | (1 << u2))
        assert (Q2 & K) == 0
        assert D.is_qk(Q2)
        assert (D.nplus_closed(K) | D.nplus_closed(Q2)) == (1 << n) - 1
        checked_k2 += 1
        if checked_k2 >= 200:
            break
    assert checked_k2 == 200

    # 1c. Exact n=6, |K|=3 sharpness counterexamples for 'Q2 disjoint from K'
    for mode in ("oriented", "digons"):
        D = Digraph(6)
        for i in range(3):
            D.add_arc(i, (i + 1) % 3)
            D.add_arc(i, 3 + i)
            if mode == "oriented":
                D.add_arc(3 + i, (i + 1) % 3)
            else:
                D.add_arc(3 + i, i)
        K = ((1 << 3) - 1) << 3
        assert D.source_free() and D.is_ok(K)
        if mode == "oriented":
            assert D.is_oriented()
        qks = D.enum_all_qks()
        disj_from_K = [q for q in qks if (q & K) == 0]
        assert len(qks) == 7 and len(disj_from_K) == 0
    print("[PASS] Suite 1: OKP-Prescribed-1-Cover (300), |K|=2 Disjoint PC (200), n=6 |K|=3 sharpness (ori & digons)")


def suite2_outkernel_refutations():
    qr = (1, 2, 4)
    # 2a. Digons n=14: P_7^{<->}
    D14 = Digraph(14)
    for i in range(7):
        for d in qr:
            D14.add_arc(i, (i + d) % 7)
        D14.add_arc(i, 7 + i)
        D14.add_arc(7 + i, i)
    K14 = ((1 << 7) - 1) << 7
    assert D14.source_free() and D14.is_ok(K14)
    qks14 = D14.enum_all_qks()
    oks14 = [q for q in qks14 if D14.is_ok(q)]
    disj_from_K = [q for q in qks14 if (q & K14) == 0]
    disj_pairs = sum(1 for i in range(len(qks14)) for j in range(i + 1, len(qks14)) if (qks14[i] & qks14[j]) == 0)
    assert len(qks14) == 57 and len(oks14) == 8 and len(disj_from_K) == 0 and disj_pairs == 0
    # Exact FSQK upper bound 3/7 < 1/2
    sym_qks = []
    for u in range(7):
        q = (1 << u)
        for w in range(7):
            if (D14.inp[u] >> w) & 1:
                q |= (1 << (7 + w))
        assert D14.is_qk(q)
        sym_qks.append(q)
    max_prob14 = max(Fraction(sum((q >> v) & 1 for q in sym_qks), 7) for v in range(14))
    assert max_prob14 == Fraction(3, 7) < Fraction(1, 2)

    # 2b. Oriented (digon-free) n=42: D42 = (P_7[C_3])^sigma
    # Vertices 0..20: T = P_7[C_3], vertex 3*i + a (i in 0..6, a in 0..2)
    # Vertices 21..41: K, vertex 21 + (3*i + a)
    D42 = Digraph(42)
    for i in range(7):
        for a in range(3):
            u = 3 * i + a
            # Internal C_3 arc: a -> (a+1)%3
            D42.add_arc(u, 3 * i + ((a + 1) % 3))
            # Inter-block P_7 arcs
            for d in qr:
                j = (i + d) % 7
                for b in range(3):
                    D42.add_arc(u, 3 * j + b)
            # Matching into K and sigma-shifted arc back to T
            D42.add_arc(u, 21 + u)
            D42.add_arc(21 + u, 3 * i + ((a + 1) % 3))
    K42 = ((1 << 21) - 1) << 21
    assert D42.is_oriented(), "D42 must be digon-free (oriented)"
    assert D42.source_free(), "D42 must be source-free"
    assert D42.is_ok(K42), "K42 must be an out-kernel of D42"

    # Verify T = {0..20} is a tournament (so every IS has |Q & T| <= 1)
    for u in range(21):
        for v in range(u + 1, 21):
            assert ((D42.out[u] >> v) & 1) ^ ((D42.out[v] >> u) & 1) == 1

    # Verify for every block w and every vertex w_a in block w:
    # N^-(x_{w_a}) = {w_a}, and the ONLY K-vertex with an arc to w_a is x_{w_{(a-1)%3}}
    for i in range(7):
        for a in range(3):
            wa = 3 * i + a
            assert D42.inp[21 + wa] == (1 << wa)
            k_in_wa = D42.inp[wa] & K42
            expected_k = 1 << (21 + 3 * i + ((a - 1) % 3))
            assert k_in_wa == expected_k

    # Verify for EVERY pair (u, v) in T x T (including u == v):
    # N^-_T(u) & N^-_T(v) contains at least one complete C_3 block w!
    for u in range(21):
        for v in range(u, 21):
            common_in = D42.inp[u] & D42.inp[v] & ((1 << 21) - 1)
            has_full_block = False
            for i in range(7):
                blk = ((1 << 3) - 1) << (3 * i)
                if (common_in & blk) == blk:
                    has_full_block = True
                    break
            assert has_full_block, f"Pair ({u},{v}) missing common in-block!"

    # Verify exact FSQK upper bound 10/21 < 1/2 via the 21 symmetric QKs:
    # Q_{3i+a} = {3i+a} U {x_{3i+(a+1)%3}} U {x_{3j+b} : j in N^-_{P_7}(i), b in 0..2}
    sym_qks42 = []
    for i in range(7):
        for a in range(3):
            u = 3 * i + a
            q = (1 << u) | (1 << (21 + 3 * i + ((a + 1) % 3)))
            for d in qr:
                j = (i - d) % 7
                for b in range(3):
                    q |= (1 << (21 + 3 * j + b))
            assert D42.is_qk(q)
            sym_qks42.append(q)
    max_prob42 = max(Fraction(sum((q >> v) & 1 for q in sym_qks42), 21) for v in range(42))
    assert max_prob42 == Fraction(10, 21) < Fraction(1, 2)
    print("[PASS] Suite 2: Out-Kernel Refutations — P_7^{<->} (n=14 digons, 0/57 disj QKs, FSQK<=3/7) & D42 (n=42 oriented, 0 disj QKs, FSQK<=10/21)")


def suite3_p7plus_2acyc1v():
    qr = (1, 2, 4)
    D = Digraph(14)
    for i in range(7):
        for d in qr:
            D.add_arc(i, (i + d) % 7)
        D.add_arc(i, 7 + i)
    assert D.is_oriented() and D.source_free()
    A1 = (1 << 0) | (1 << 1) | (1 << 2) | (((1 << 7) - 1) << 7)
    A2 = (1 << 3) | (1 << 4) | (1 << 5)
    r = (1 << 6)
    assert (A1 | A2 | r) == (1 << 14) - 1 and (A1 & A2) == 0 and (A1 & r) == 0 and (A2 & r) == 0
    assert D.is_acyclic(A1) and D.is_acyclic(A2)
    qks = D.enum_all_qks()
    disj = sum(1 for i in range(len(qks)) for j in range(i + 1, len(qks)) if (qks[i] & qks[j]) == 0)
    assert len(qks) == 56 and disj == 0
    print("[PASS] Suite 3: P_7^+ (n=14) is 2-Acyclic + 1 Vertex (A1=10v acyc, A2=3v acyc, r=6) with 56 QKs & 0 disjoint QKs")


def try_3okp_constructive(D, A1, A2, A3):
    tA1 = A1 | (A2 & ~D.out_of_set(A1))
    tA2 = A2 & D.out_of_set(A1)
    npt1 = D.out_of_set(tA1)
    tA1p = tA1 | (A3 & ~npt1)
    A3p = A3 & npt1
    W = tA2 | A3p
    U = tA1p & ~D.out_of_set(W)
    KU = D.find_ok_subset(U)
    assert KU is not None
    Wp = W & ~D.out_of_set(KU)
    KWp = D.find_ok_subset(Wp)
    if KWp is None:
        return None
    Q1 = KU | KWp
    B1 = tA1p & ~KU
    Y = W & ~D.out_of_set(B1)
    QY = D.find_qk_subset(Y)
    B1p = B1 & ~D.out_of_set(QY)
    KB1p = D.find_ok_subset(B1p)
    assert KB1p is not None
    Q2 = QY | KB1p
    full = (1 << D.n) - 1
    assert D.is_qk(Q1) and D.is_qk(Q2)
    assert (Q1 & Q2) == 0
    assert (D.nplus_closed(Q1) | D.nplus_closed(Q2)) == full
    return (Q1, Q2)


def suite4_asymmetric_3okp_and_avoidance():
    rng = random.Random(202604)
    # 4a. Constructively verify Asymmetric 3-OKP Theorem on 100 4-col+1v, 100 5-col, 100 6-col (ori & digons)
    ps6 = [(0, 1, 2, 3), (2, 3, 0, 1), (0, 2, 1, 3), (1, 3, 0, 2), (0, 3, 1, 2), (1, 2, 0, 3)]
    counts = {"4col+1v": 0, "5col": 0, "6col": 0}
    for kind in ("4col+1v", "5col", "6col"):
        tested = 0
        while tested < 100:
            digons = (tested % 2 == 1)
            if kind == "4col+1v":
                n = 9
                col = [i % 4 for i in range(8)] + [4]
                k_cols = 5
            elif kind == "5col":
                n = 10
                col = [i % 5 for i in range(10)]
                k_cols = 5
            else:
                n = 12
                col = [i % 6 for i in range(12)]
                k_cols = 6
            D = Digraph(n)
            for i in range(n):
                for j in range(i + 1, n):
                    if col[i] == col[j]:
                        continue
                    if digons:
                        if rng.random() < 0.35:
                            D.add_arc(i, j)
                        if rng.random() < 0.35:
                            D.add_arc(j, i)
                    else:
                        if rng.random() < 0.7:
                            D.add_arc(i, j) if rng.random() < 0.5 else D.add_arc(j, i)
            if not D.source_free():
                continue
            C = [0] * k_cols
            for i in range(n):
                C[col[i]] |= (1 << i)
            closed = False
            if kind == "4col+1v":
                for a, b, c, d in ps6:
                    if try_3okp_constructive(D, C[a] | C[b], C[c] | C[d], C[4]) is not None:
                        closed = True
                        break
            elif kind == "5col":
                for m in range(5):
                    rem = [i for i in range(5) if i != m]
                    for a, b, c, d in ps6:
                        if try_3okp_constructive(D, C[rem[a]] | C[rem[b]], C[rem[c]] | C[rem[d]], C[m]) is not None:
                            closed = True
                            break
                    if closed:
                        break
            else:
                for x in range(6):
                    for y in range(x + 1, 6):
                        rem = [i for i in range(6) if i != x and i != y]
                        for a, b, c, d in ps6:
                            if try_3okp_constructive(D, C[x] | C[y], C[rem[a]] | C[rem[b]], C[rem[c]] | C[rem[d]]) is not None:
                                closed = True
                                break
                        if closed:
                            break
                    if closed:
                        break
            assert closed, f"Unexpected failure on random {kind}"
            tested += 1
            counts[kind] += 1

    # 4b. Verify exact n=9 all6_in_2b obstruction
    adj9 = [
        [2, 8], [0, 3, 4, 7], [1, 7, 8], [0, 2], [2, 5, 7],
        [0, 2, 6, 7], [0, 1, 7], [0, 8], [1, 3, 4, 5, 6]
    ]
    D9 = Digraph(9, [(u, v) for u, nbrs in enumerate(adj9) for v in nbrs])
    assert D9.is_oriented() and D9.source_free()
    C9 = [(1 << 0) | (1 << 4), (1 << 1) | (1 << 5), (1 << 2) | (1 << 6), (1 << 3) | (1 << 7)]
    for c in C9:
        assert D9.is_is(c)
    for a, b, c, d in ps6:
        assert try_3okp_constructive(D9, C9[a] | C9[b], C9[c] | C9[d], 1 << 8) is None
    qks9 = D9.enum_all_qks()
    full9 = (1 << 9) - 1
    dqk9 = sum(1 for i in range(len(qks9)) for j in range(i + 1, len(qks9)) if (qks9[i] & qks9[j]) == 0)
    dpc9 = sum(
        1 for i in range(len(qks9)) for j in range(i + 1, len(qks9))
        if (qks9[i] & qks9[j]) == 0 and (D9.nplus_closed(qks9[i]) | D9.nplus_closed(qks9[j])) == full9
    )
    assert len(qks9) == 11 and dqk9 == 42 and dpc9 == 18

    # 4c. Verify 2-line Universal Single-Vertex Avoidance Lemma on 200 random source-free digraphs
    avoided = 0
    while avoided < 200:
        n = rng.randint(4, 10)
        D = Digraph(n)
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < 0.35:
                    D.add_arc(i, j)
        if not D.source_free():
            continue
        r = rng.randrange(n)
        u = (D.inp[r] & -D.inp[r]).bit_length() - 1
        # Build H = D - {r}
        idx_map = [i for i in range(n) if i != r]
        H = Digraph(n - 1)
        for a, oa in enumerate(idx_map):
            for b, ob in enumerate(idx_map):
                if (D.out[oa] >> ob) & 1:
                    H.add_arc(a, b)
        u_h = idx_map.index(u)
        Q_h = okp_prescribed_1cover(H, 1 << u_h)
        Q = 0
        for a, oa in enumerate(idx_map):
            if (Q_h >> a) & 1:
                Q |= (1 << oa)
        assert ((Q >> r) & 1) == 0 and D.is_qk(Q)
        avoided += 1

    print("[PASS] Suite 4: Asymmetric 3-OKP (300/300: 4col+1v, 5col, 6col), n=9 all6_in_2b (11 QKs, 18 disj PC), Single-Vertex Avoidance (200/200)")


if __name__ == "__main__":
    suite1_okp_1cover_and_k2()
    suite2_outkernel_refutations()
    suite3_p7plus_2acyc1v()
    suite4_asymmetric_3okp_and_avoidance()
    print("ALL 4 SUITES PASSED (EXACT ARITHMETIC).")
