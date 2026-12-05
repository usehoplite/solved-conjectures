#!/usr/bin/env python3
"""
SQK Lane 232 — Exact Integer Verifier
Independently verifies:
  1. Audit of Lane 231 Theorems 3.1+–3.3+ (cross-in-covered 2-dicoloring, arbitrary degree,
     digons, sinks, sources, disconnected/non-SC) on 120 adversarial digraphs.
  2. Audit of Lane 231 Theorem 3.4 (Exact Distance-3 Chain Obstruction & Independent-Boundary
     Closure) and Theorem 3.5 (Maximal-Grow Obstruction) on 100+ exact instances each, plus #98.
  3. Theorem 3.6 (Unconditional Block-Swap Validity & Source-Promotion Lemma),
     Cross-In-Cover Projection Lemma, Theorem 3.7 (Disjoint-K2 Strong-P Criterion),
     and Theorem 3.8 (Size-Monotonicity) on 150 adversarial arbitrary-degree instances.
  4. Exact verification of all three Block-Swap cycle witnesses (Mode 0 at n=8, Mode 2 at n=10,
     and Mode 1/3 at n=12 oriented), plus Disjoint-K2 and Side-Swap Strong-P closures on them.
"""
import random
import sys


class Digraph:
    def __init__(self, n, arcs=()):
        self.n = n
        self.out = [0] * n
        self.inn = [0] * n
        for u, v in arcs:
            if u != v:
                self.out[u] |= 1 << v
                self.inn[v] |= 1 << u

    @classmethod
    def from_str(cls, n, s):
        arcs = []
        for tok in s.split():
            u, v = tok.split("->")
            arcs.append((int(u), int(v)))
        return cls(n, arcs)

    @property
    def all_mask(self):
        return (1 << self.n) - 1

    def is_source_free(self):
        return all(self.inn[v] != 0 for v in range(self.n))

    def has_digon(self):
        for u in range(self.n):
            if self.out[u] & self.inn[u]:
                return True
        return False

    def has_sink(self):
        return any(self.out[v] == 0 for v in range(self.n))

    def is_sc(self):
        if self.n <= 1:
            return True
        for adj in (self.out, self.inn):
            vis = 1
            stack = [0]
            while stack:
                u = stack.pop()
                nxt = adj[u] & ~vis
                while nxt:
                    lsb = nxt & -nxt
                    v = lsb.bit_length() - 1
                    nxt ^= lsb
                    vis |= lsb
                    stack.append(v)
            if vis != self.all_mask:
                return False
        return True

    def is_dag(self, S):
        rem = S
        while rem:
            srcs = 0
            tmp = rem
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                tmp ^= lsb
                if (self.inn[v] & rem) == 0:
                    srcs |= lsb
            if srcs == 0:
                return False
            rem &= ~srcs
        return True

    def dag_sources(self, S):
        srcs = 0
        tmp = S
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            if (self.inn[v] & S) == 0:
                srcs |= lsb
        return srcs

    def dag_kernel(self, S):
        assert self.is_dag(S), "dag_kernel called on cyclic subset"
        rem = S
        K = 0
        while rem:
            srcs = self.dag_sources(rem)
            assert srcs != 0
            K |= srcs
            kill = srcs | self.np_open(srcs)
            rem &= ~kill
        return K

    def np_open(self, S):
        r = 0
        tmp = S
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            r |= self.out[v]
        return r

    def np_closed(self, S):
        return S | self.np_open(S)

    def nm_open(self, S):
        r = 0
        tmp = S
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            r |= self.inn[v]
        return r

    def np2_closed(self, S):
        return self.np_closed(self.np_closed(S))

    def is_indep(self, S):
        tmp = S
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            if self.out[v] & S:
                return False
        return True

    def is_qk(self, Q):
        return self.is_indep(Q) and self.np2_closed(Q) == self.all_mask

    def is_strong_p(self, Q1, Q2):
        return (Q1 & Q2) == 0 and self.is_qk(Q1) and self.is_qk(Q2)

    def is_cic(self, V1):
        V2 = self.all_mask ^ V1
        return self.is_dag(V1) and self.is_dag(V2) and (V1 & ~self.np_open(V2)) == 0

    def make_cic(self, V1):
        """Cross-In-Cover Projection Lemma: move V1 \\ N^+(V2) to V2 repeatedly."""
        assert self.is_dag(V1) and self.is_dag(self.all_mask ^ V1)
        while True:
            V2 = self.all_mask ^ V1
            uncov = V1 & ~self.np_open(V2)
            if uncov == 0:
                break
            V1 &= ~uncov
            assert self.is_dag(V1) and self.is_dag(self.all_mask ^ V1)
        assert self.is_cic(V1)
        return V1

    def greedy_grow(self, V1):
        assert self.is_cic(V1)
        changed = True
        while changed:
            changed = False
            V2 = self.all_mask ^ V1
            for x in range(self.n):
                if (V2 >> x) & 1 and self.is_cic(V1 | (1 << x)):
                    V1 |= (1 << x)
                    changed = True
                    break
        return V1

    def is_maximal_cic(self, V1):
        if not self.is_cic(V1):
            return False
        V2 = self.all_mask ^ V1
        for x in range(self.n):
            if (V2 >> x) & 1 and self.is_cic(V1 | (1 << x)):
                return False
        return True

    def thm33_data(self, V1):
        V2 = self.all_mask ^ V1
        K1 = self.dag_kernel(V1)
        K2 = self.dag_kernel(V2)
        W = V2 & ~(K2 | self.np_closed(K1) | self.nm_open(K1))
        KW = self.dag_kernel(W)
        K1s = K1 | KW
        B = (K2 | self.nm_open(K1)) & (V2 & ~self.np_closed(K1))
        U = self.all_mask & ~self.np2_closed(K1s)
        return K1, K2, W, KW, K1s, B, U

    def block_swap_step(self, V1, s):
        V2 = self.all_mask ^ V1
        Sv = 0
        for v in range(self.n):
            if (V1 >> v) & 1 and (self.inn[v] & V2) == (1 << s):
                Sv |= (1 << v)
        V1_next = (V1 & ~Sv) | (1 << s)
        return V1_next, Sv


def bits(m, n):
    return [v for v in range(n) if (m >> v) & 1]


def gen_random_2dicol(rng, n, p_dag, p_cross, allow_digons=True, allow_sources=False):
    while True:
        k = rng.randint(1, n - 1)
        perm = list(range(n))
        rng.shuffle(perm)
        V1 = sum(1 << perm[i] for i in range(k))
        arcs = []
        for i in range(k):
            for j in range(i + 1, k):
                if rng.random() < p_dag:
                    arcs.append((perm[i], perm[j]))
        for i in range(k, n):
            for j in range(i + 1, n):
                if rng.random() < p_dag:
                    arcs.append((perm[i], perm[j]))
        for i in range(k):
            for j in range(k, n):
                if allow_digons:
                    if rng.random() < p_cross:
                        arcs.append((perm[i], perm[j]))
                    if rng.random() < p_cross:
                        arcs.append((perm[j], perm[i]))
                else:
                    if rng.random() < p_cross:
                        if rng.random() < 0.5:
                            arcs.append((perm[i], perm[j]))
                        else:
                            arcs.append((perm[j], perm[i]))
        D = Digraph(n, arcs)
        if not allow_sources:
            ok = True
            for idx, v in enumerate(perm):
                if D.inn[v] == 0:
                    if idx < k:
                        cands = [perm[j] for j in range(k, n) if allow_digons or not ((D.out[v] >> perm[j]) & 1)]
                    else:
                        cands = [perm[i] for i in range(k) if allow_digons or not ((D.out[v] >> perm[i]) & 1)]
                    if not cands:
                        ok = False
                        break
                    u = rng.choice(cands)
                    D.out[u] |= 1 << v
                    D.inn[v] |= 1 << u
            if not ok or not D.is_source_free():
                continue
        return D, V1


def gate1_audit_thm31_to_33():
    """Audit Theorems 3.1+–3.3+ on 120 adversarial 2-dicolorable digraphs (digons, sinks, sources, non-SC)."""
    rng = random.Random(23201)
    tested = digons = sinks = sources = non_sc = 0
    while tested < 120:
        n = rng.randint(5, 11)
        allow_dig = (tested % 2 == 0)
        allow_src = (tested % 5 == 0)
        pd = rng.choice([0.15, 0.35, 0.6, 0.85])
        pc = rng.choice([0.15, 0.3, 0.55, 0.8])
        D, V1 = gen_random_2dicol(rng, n, pd, pc, allow_digons=allow_dig, allow_sources=allow_src)
        V1 = D.make_cic(V1)
        V2 = D.all_mask ^ V1
        K1, K2, W, KW, K1s, B, U = D.thm33_data(V1)

        # Thm 3.1+: K2 is unconditionally a QK of D (even with digons, sinks, or sources!)
        assert D.is_qk(K2), "Thm 3.1+ failed!"
        # Thm 3.3+: K1* independent, disjoint from K2, N^+[K1*] u N^+[K2] = V
        assert D.is_indep(K1s), "Thm 3.3+ independence failed!"
        assert (K1s & K2) == 0, "Thm 3.3+ disjointness failed!"
        assert (D.np_closed(K1s) | D.np_closed(K2)) == D.all_mask, "Thm 3.3+ 1-step union failed!"
        # Exact partition of V2 = (V2 cap N^+[K1]) u B u W
        p1 = V2 & D.np_closed(K1)
        assert (p1 & B) == 0 and (p1 & W) == 0 and (B & W) == 0
        assert (p1 | B | W) == V2
        # U == 0 <=> (K1*, K2) is Strong-P
        assert (U == 0) == D.is_strong_p(K1s, K2)

        tested += 1
        if D.has_digon(): digons += 1
        if D.has_sink(): sinks += 1
        if not D.is_source_free(): sources += 1
        if not D.is_sc(): non_sc += 1

    print(f"[PASS] Gate 1 (Thms 3.1+–3.3+ audit): {tested}/120 verified "
          f"(digons={digons}, sinks={sinks}, with_sources={sources}, non_SC={non_sc})")


def gate2_audit_thm34_35_and_98():
    """Audit Theorems 3.4 & 3.5 on >=100 exact U!=0 instances each + 100 independent-boundary instances + #98."""
    # 1. Exact re-verification of #98
    D98 = Digraph.from_str(6, "3->5 5->4 4->3 5->0 0->4 4->1 1->3 3->2 2->5")
    assert D98.is_source_free() and not D98.has_digon() and D98.is_sc()
    assert all(bin(D98.out[v]).count("1") <= 2 for v in range(6))
    # Minimal FVSes of #98: {3}, {4}, {5}
    min_fvses = [1 << 3, 1 << 4, 1 << 5]
    for V1 in min_fvses:
        assert D98.is_cic(V1)
        _, _, _, _, _, _, U = D98.thm33_data(V1)
        assert U != 0, "#98 should escape minimal-FVS Thm 3.3"
    # Cross-in-covered closure V1' = {0, 1, 3}, V2' = {2, 4, 5}
    V1p = (1 << 0) | (1 << 1) | (1 << 3)
    assert D98.is_cic(V1p)
    K1, K2, W, KW, K1s, B, U = D98.thm33_data(V1p)
    assert U == 0 and K1s == ((1 << 0) | (1 << 1)) and K2 == ((1 << 2) | (1 << 4))
    assert D98.is_strong_p(K1s, K2)
    # Also 1-step Block-Swap from V1 = {3}: U = {1} (3->2->5->0->4, dist 3 to 1), S(1) = empty -> V1_bs = {1, 3}
    U98_3 = D98.thm33_data(1 << 3)[6]
    assert U98_3 == (1 << 1)
    V1_bs, Sv = D98.block_swap_step(1 << 3, 1)
    assert D98.is_cic(V1_bs) and D98.thm33_data(V1_bs)[6] == 0

    # 2. Verify Theorem 3.4 (100 U!=0 instances + 100 edgeless-B instances) & Theorem 3.5 (100 maximal U!=0 instances)
    rng = random.Random(23202)
    t34_u_cnt = 0
    t34_indepB_cnt = 0
    t35_max_cnt = 0
    t34_dig = t34_sink = t34_nonsc = 0
    t35_dig = t35_sink = t35_nonsc = 0

    while t34_u_cnt < 100 or t34_indepB_cnt < 100 or t35_max_cnt < 100:
        n = rng.randint(6, 11)
        allow_dig = (rng.random() < 0.5)
        D, V1 = gen_random_2dicol(rng, n, rng.choice([0.2, 0.4, 0.6]), rng.choice([0.15, 0.3]), allow_digons=allow_dig)
        V1 = D.make_cic(V1)
        K1, K2, W, KW, K1s, B, U = D.thm33_data(V1)

        # Check Theorem 3.4 when B is edgeless
        if D.is_indep(B) and t34_indepB_cnt < 100:
            assert U == 0 and D.is_strong_p(K1s, K2), "Independent-Boundary Closure failed!"
            t34_indepB_cnt += 1

        # Check Theorem 3.4 when U != 0
        if U != 0 and t34_u_cnt < 100:
            assert (U & ~B) == 0, "U not subset of B"
            assert D.is_dag(U), "D[U] not a DAG"
            srcs_U = D.dag_sources(U)
            assert srcs_U != 0
            for s in bits(srcs_U, n):
                assert D.inn[s] != 0
                assert (D.inn[s] & V1) == 0, "source of D[U] has V1 in-neighbor!"
                allowed_y = B & ~(U | D.np_closed(KW))
                assert (D.inn[s] & ~allowed_y) == 0, "y not in B \\ (U u N^+[KW])!"
                for y in bits(D.inn[s], n):
                    # Exact distance 2 from K1*
                    assert not ((D.np_closed(K1s) >> y) & 1)
                    assert (D.np2_closed(K1s) >> y) & 1
                    # {y, s} cap (N^-(K1) \ K2) != empty
                    nm_minus_k2 = D.nm_open(K1) & ~K2
                    assert ((nm_minus_k2 >> y) & 1) or ((nm_minus_k2 >> s) & 1)
            t34_u_cnt += 1
            if D.has_digon(): t34_dig += 1
            if D.has_sink(): t34_sink += 1
            if not D.is_sc(): t34_nonsc += 1

        # Check Theorem 3.5 at maximal cross-in-covered 2-dicoloring
        V1m = D.greedy_grow(V1)
        assert D.is_maximal_cic(V1m)
        _, _, _, _, _, _, Um = D.thm33_data(V1m)
        if Um != 0 and t35_max_cnt < 100:
            V2m = D.all_mask ^ V1m
            for s in bits(Um, n):
                assert (D.inn[s] & V1m) == 0, "Thm 3.5: s in U has V1 in-neighbor!"
                assert D.is_dag(V1m | (1 << s)), "Thm 3.5: V1 u {s} not acyclic!"
                assert (D.inn[s] & (V2m & ~(1 << s))) != 0, "Thm 3.5: s lacks in-neighbor in V2 \\ {s}!"
                Sv = [v for v in bits(V1m, n) if (D.inn[v] & V2m) == (1 << s)]
                assert len(Sv) >= 1, "Thm 3.5: s is not unique V2-in-neighbor of any v in V1!"
            t35_max_cnt += 1
            if D.has_digon(): t35_dig += 1
            if D.has_sink(): t35_sink += 1
            if not D.is_sc(): t35_nonsc += 1

    print(f"[PASS] Gate 2 (Thms 3.4–3.5 & #98 audit): #98 closed (V1'={{0,1,3}} -> ({{0,1}},{{2,4}})); "
          f"Thm3.4 U!=0={t34_u_cnt}/100 (dig={t34_dig},sink={t34_sink},nonSC={t34_nonsc}), "
          f"indepB={t34_indepB_cnt}/100; Thm3.5 max={t35_max_cnt}/100 "
          f"(dig={t35_dig},sink={t35_sink},nonSC={t35_nonsc})")


def gate3_verify_block_swap_theorems():
    """Verify Theorems 3.6, 3.7, 3.8 on 150 adversarial arbitrary-degree U!=0 instances."""
    rng = random.Random(23203)
    tested = 0
    disj_k2_hits = 0
    while tested < 150:
        n = rng.randint(6, 12)
        D, V1 = gen_random_2dicol(rng, n, rng.choice([0.2, 0.45, 0.7]), rng.choice([0.15, 0.3]),
                                  allow_digons=(tested % 2 == 0))
        V1 = D.make_cic(V1)
        if tested % 3 == 0:
            V1 = D.greedy_grow(V1)
        K1, K2, W, KW, K1s, B, U = D.thm33_data(V1)
        if U == 0:
            continue
        for s in bits(U, n):
            V1p, Sv = D.block_swap_step(V1, s)
            V2p = D.all_mask ^ V1p
            # Thm 3.6(1): unconditionally valid cross-in-covered 2-dicoloring
            assert D.is_cic(V1p), "Thm 3.6(1) failed!"
            # Thm 3.6(2): s is a source of D[V1'], hence s in K1'
            assert (D.inn[s] & V1p) == 0
            K1p = D.dag_kernel(V1p)
            assert (K1p >> s) & 1, "Thm 3.6(2) failed!"
            # Thm 3.6(3): src(D[S(s)]) subset of src(D[V2']) subset of K2'
            src_Sv = D.dag_sources(Sv)
            src_V2p = D.dag_sources(V2p)
            K2p = D.dag_kernel(V2p)
            assert (src_Sv & ~src_V2p) == 0 and (src_Sv & ~K2p) == 0, "Thm 3.6(3) failed!"
            # Thm 3.6(4): K2' is a QK of D and s not in K2'
            assert D.is_qk(K2p) and not ((K2p >> s) & 1), "Thm 3.6(4) failed!"
            # Thm 3.7: if K2 \ {s} subset of N^+(src(D[S(s)])), then (K2, K2') is Strong-P
            if ((K2 & ~(1 << s)) & ~D.np_open(src_Sv)) == 0:
                assert (K2 & K2p) == 0 and D.is_strong_p(K2, K2p), "Thm 3.7 failed!"
                disj_k2_hits += 1
            # Thm 3.8: exact size identity |V1'| = |V1| + 1 - |S(s)|
            assert bin(V1p).count("1") == bin(V1).count("1") + 1 - bin(Sv).count("1")
        tested += 1

    print(f"[PASS] Gate 3 (Block-Swap Thms 3.6–3.8): {tested}/150 U!=0 instances verified "
          f"(all s in U; Thm 3.7 Disjoint-K2 criterion triggered {disj_k2_hits} times)")


def gate4_verify_cycle_witnesses():
    """Verify exact Block-Swap cycle witnesses for Modes 0 (n=8), 2 (n=10), and 1/3 (n=12 oriented)."""
    # 1. Mode 0 (pure Block-Swap, lowest s in U) cycle at n=8, period 5
    D8 = Digraph.from_str(
        8,
        "0->3 0->6 1->6 1->7 2->0 2->3 4->0 4->1 4->3 5->2 5->3 5->4 7->0 7->5 7->6",
    )
    assert D8.is_source_free() and not D8.has_digon()
    cyc8 = [74, 78, 92, 104, 200]
    for i, V1 in enumerate(cyc8):
        assert D8.is_cic(V1)
        U = D8.thm33_data(V1)[6]
        assert U != 0
        s = (U & -U).bit_length() - 1
        V1_next, _ = D8.block_swap_step(V1, s)
        assert V1_next == cyc8[(i + 1) % len(cyc8)], f"n=8 Mode 0 step {i} mismatch"
    # Closed by Mode 3 (Grow + Block-Swap) in <= 2 steps
    cur = cyc8[0]
    for _ in range(5):
        cur = D8.greedy_grow(cur)
        U = D8.thm33_data(cur)[6]
        if U == 0:
            break
        srcs_U = D8.dag_sources(U)
        s = (srcs_U & -srcs_U).bit_length() - 1
        cur, _ = D8.block_swap_step(cur, s)
    assert D8.thm33_data(cur)[6] == 0

    # 2. Mode 2 (pure Block-Swap, source of D[U]) cycle at n=10, period 4
    D10 = Digraph.from_str(
        10,
        "0->1 0->7 0->8 1->2 1->5 1->7 2->7 2->8 4->2 4->7 4->9 5->2 5->3 5->4 5->6 5->9 "
        "6->0 6->2 6->3 8->4 9->2 9->3",
    )
    assert D10.is_source_free() and not D10.has_digon()
    cyc10 = [424, 394, 393, 456]
    for i, V1 in enumerate(cyc10):
        assert D10.is_cic(V1)
        U = D10.thm33_data(V1)[6]
        assert U != 0
        srcs_U = D10.dag_sources(U)
        s = (srcs_U & -srcs_U).bit_length() - 1
        V1_next, _ = D10.block_swap_step(V1, s)
        assert V1_next == cyc10[(i + 1) % len(cyc10)], f"n=10 Mode 2 step {i} mismatch"
    # Closed by Mode 3 (Grow + Block-Swap) in <= 3 steps
    cur = cyc10[0]
    for _ in range(5):
        cur = D10.greedy_grow(cur)
        U = D10.thm33_data(cur)[6]
        if U == 0:
            break
        srcs_U = D10.dag_sources(U)
        s = (srcs_U & -srcs_U).bit_length() - 1
        cur, _ = D10.block_swap_step(cur, s)
    assert D10.thm33_data(cur)[6] == 0

    # 3. Mode 1 & Mode 3 (Grow + Block-Swap, unique source of D[U]) cycle at n=12, oriented, period 4
    D12 = Digraph.from_str(
        12,
        "1->0 1->2 1->5 1->6 1->8 2->0 2->8 3->0 4->0 4->3 4->8 5->0 5->3 5->8 5->9 5->11 "
        "6->3 6->8 7->0 7->4 8->3 9->2 9->3 9->6 9->8 10->1 10->3 10->4 10->6 10->7 "
        "11->2 11->6 11->9 11->10",
    )
    assert D12.is_source_free() and not D12.has_digon()
    cyc12 = [991, 1885, 3037, 1021]
    expected_s = [10, 11, 5, 1]
    k2_orbit = []
    for i, V1 in enumerate(cyc12):
        assert D12.is_maximal_cic(V1), f"n=12 state {i} not maximal!"
        K1, K2, W, KW, K1s, B, U = D12.thm33_data(V1)
        assert U == (1 << expected_s[i]), f"n=12 state {i} U mismatch: {bits(U, 12)}"
        k2_orbit.append(K2)
        V1_bs, Sv = D12.block_swap_step(V1, expected_s[i])
        V1_next = D12.greedy_grow(V1_bs)
        assert V1_next == cyc12[(i + 1) % 4], f"n=12 Mode 3 step {i} mismatch"

    # Verify Disjoint-K2 closure at Step 1: K2^(0) = {5, 10}, K2^(1) = {1, 7, 11}
    assert k2_orbit[0] == ((1 << 5) | (1 << 10))
    assert k2_orbit[1] == ((1 << 1) | (1 << 7) | (1 << 11))
    assert D12.is_strong_p(k2_orbit[0], k2_orbit[1]), "n=12 Disjoint-K2 Strong-P failed!"
    # Verify Side-Swap closure at Step 0 (without grow): V1_sw = {5} -> U == 0
    V1_sw = D12.make_cic(D12.all_mask ^ cyc12[0])
    assert V1_sw == (1 << 5)
    K1_sw, K2_sw, _, _, K1s_sw, _, U_sw = D12.thm33_data(V1_sw)
    assert U_sw == 0 and D12.is_strong_p(K1s_sw, K2_sw), "n=12 Side-Swap Strong-P failed!"

    print("[PASS] Gate 4 (Exact Block-Swap cycle witnesses): "
          "n=8 Mode 0 (period 5), n=10 Mode 2 (period 4), n=12 Mode 1/3 oriented (period 4, "
          "unique singleton U rotating 10->11->5->1); closed at step 1 by Disjoint-K2 "
          "({5,10}, {1,7,11}) and at step 0 by Side-Swap (V1={5}, U=empty)")


def main():
    gate1_audit_thm31_to_33()
    gate2_audit_thm34_35_and_98()
    gate3_verify_block_swap_theorems()
    gate4_verify_cycle_witnesses()
    print("\nALL 4 EXACT-INTEGER VERIFICATION GATES PASSED (0 errors).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
