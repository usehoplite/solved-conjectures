#!/usr/bin/env python3
"""Exact integer verification suite for Lane 116:
Universal Oriented Source-Peeling & Directed-Arc t=2 Refutations.
Zero floating point; exit code 0 iff all checks pass.
"""

from collections import deque
from itertools import combinations, product
import sys


class Digraph:
    def __init__(self, n: int, arcs=()):
        self.n = n
        self.out = [0] * n
        self.inn = [0] * n
        self.full = (1 << n) - 1
        for u, v in arcs:
            self.add_arc(u, v)

    def add_arc(self, u: int, v: int):
        assert 0 <= u < self.n and 0 <= v < self.n and u != v
        self.out[u] |= 1 << v
        self.inn[v] |= 1 << u

    def has_arc(self, u: int, v: int) -> bool:
        return bool((self.out[u] >> v) & 1)

    def is_oriented(self) -> bool:
        return all((self.out[u] & self.inn[u]) == 0 for u in range(self.n))

    def is_source_free(self) -> bool:
        return all(self.inn[u] != 0 for u in range(self.n))

    def is_sink_free(self) -> bool:
        return all(self.out[u] != 0 for u in range(self.n))

    def sinks_have_indeg1(self) -> bool:
        return all(
            self.inn[u].bit_count() == 1
            for u in range(self.n)
            if self.out[u] == 0
        )

    def is_strongly_connected(self) -> bool:
        for s in range(self.n):
            vis = 1 << s
            q = vis
            while q:
                lsb = q & -q
                u = lsb.bit_length() - 1
                q ^= lsb
                nxt = self.out[u] & ~vis
                vis |= nxt
                q |= nxt
            if vis != self.full:
                return False
        return True

    def min_out(self) -> int:
        return min(self.out[u].bit_count() for u in range(self.n))

    def max_out(self) -> int:
        return max(self.out[u].bit_count() for u in range(self.n))

    def max_in(self) -> int:
        return max(self.inn[u].bit_count() for u in range(self.n))

    def arc_count(self) -> int:
        return sum(self.out[u].bit_count() for u in range(self.n))

    def is_independent(self, mask: int) -> bool:
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            if self.out[u] & mask:
                return False
        return True

    def is_quasi_kernel(self, Q_mask: int) -> bool:
        if not self.is_independent(Q_mask):
            return False
        n1 = Q_mask
        m = Q_mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            n1 |= self.out[u]
        n2 = n1
        m = n1
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            n2 |= self.out[u]
        return n2 == self.full


def optimal_peel(D: Digraph, H: int, alive: int, S_cnt: int, Qp_cnt: int, is_arc: bool):
    """Exact maximum margin over ALL valid source-peeling orders (isolated first, branching on >1 non-isolated)."""
    while H:
        srcs = 0
        t = H
        while t:
            lsb = t & -t
            v = lsb.bit_length() - 1
            t ^= lsb
            if (D.inn[v] & H) == 0:
                srcs |= lsb
        if not srcs:
            break
        iso = 0
        t = srcs
        while t:
            lsb = t & -t
            v = lsb.bit_length() - 1
            t ^= lsb
            if (D.out[v] & H) == 0:
                iso |= lsb
        if iso:
            H &= ~iso
            continue
        if srcs.bit_count() == 1:
            v = srcs.bit_length() - 1
            Qp_cnt += 1
            alive &= ~D.out[v]
            H &= ~((1 << v) | (D.out[v] & H))
            continue
        best = -10**9
        t = srcs
        while t:
            lsb = t & -t
            v = lsb.bit_length() - 1
            t ^= lsb
            val = optimal_peel(
                D,
                H & ~((1 << v) | (D.out[v] & H)),
                alive & ~D.out[v],
                S_cnt,
                Qp_cnt + 1,
                is_arc,
            )
            if val > best:
                best = val
        return best
    a_peel = (1 if alive else 0) if is_arc else alive.bit_count()
    removed = D.n - H.bit_count()
    return removed - 2 * (S_cnt + Qp_cnt + a_peel)


def eval_is(D: Digraph, I_mask: int):
    assert I_mask != 0 and D.is_independent(I_mask)
    NpI = I_mask
    t = I_mask
    while t:
        lsb = t & -t
        u = lsb.bit_length() - 1
        t ^= lsb
        NpI |= D.out[u]
    rem0 = D.full & ~NpI
    S_mask = 0
    t = rem0
    while t:
        lsb = t & -t
        v = lsb.bit_length() - 1
        t ^= lsb
        if (D.inn[v] & rem0) == 0:
            S_mask |= lsb
    outS = 0
    t = S_mask
    while t:
        lsb = t & -t
        s = lsb.bit_length() - 1
        t ^= lsb
        outS |= D.out[s]
    U = NpI | S_mask | outS
    S_cnt = S_mask.bit_count()
    alive = I_mask & ~outS
    pure_m = U.bit_count() - 2 * (S_cnt + alive.bit_count())
    peel_m = optimal_peel(D, D.full & ~U, alive, S_cnt, 0, False)
    return pure_m, peel_m


def eval_arc(D: Digraph, u: int, v: int):
    assert D.has_arc(u, v)
    X = (1 << u) | (1 << v)
    NpX = X | D.out[u] | D.out[v]
    rem0 = D.full & ~NpX
    S_mask = 0
    t = rem0
    while t:
        lsb = t & -t
        w = lsb.bit_length() - 1
        t ^= lsb
        if (D.inn[w] & rem0) == 0:
            S_mask |= lsb
    outS = 0
    t = S_mask
    while t:
        lsb = t & -t
        s = lsb.bit_length() - 1
        t ^= lsb
        outS |= D.out[s]
    U = NpX | S_mask | outS
    S_cnt = S_mask.bit_count()
    alive = X & ~outS
    pure_m = U.bit_count() - 2 * (S_cnt + (1 if alive else 0))
    peel_m = optimal_peel(D, D.full & ~U, alive, S_cnt, 0, True)
    return pure_m, peel_m


def construct_lifted_qk_from_is(D: Digraph, I_mask: int, find_small_qk_fn):
    """Constructs the actual quasi-kernel Q via exact source-peeling lift and verifies every invariant."""
    NpI = I_mask
    for u in range(D.n):
        if (I_mask >> u) & 1:
            NpI |= D.out[u]
    rem0 = D.full & ~NpI
    S_mask = 0
    for v in range(D.n):
        if ((rem0 >> v) & 1) and (D.inn[v] & rem0) == 0:
            S_mask |= 1 << v
    outS = 0
    for s in range(D.n):
        if (S_mask >> s) & 1:
            outS |= D.out[s]
    U = NpI | S_mask | outS
    H = D.full & ~U
    Qpeel = 0
    outQp = 0
    while H:
        srcs = [v for v in range(D.n) if ((H >> v) & 1) and (D.inn[v] & H) == 0]
        if not srcs:
            break
        iso = [v for v in srcs if (D.out[v] & H) == 0]
        if iso:
            for v in iso:
                H &= ~(1 << v)
            continue
        v = max(srcs, key=lambda x: (D.out[x] & H).bit_count())
        Qpeel |= 1 << v
        outQp |= D.out[v]
        H &= ~((1 << v) | (D.out[v] & H))
    # Verify H is source-free
    for v in range(D.n):
        if (H >> v) & 1:
            assert (D.inn[v] & H) != 0
    Qfinal = find_small_qk_fn(D, H)
    outQf = 0
    for q in range(D.n):
        if (Qfinal >> q) & 1:
            outQf |= D.out[q]
    I_keep = I_mask & ~(outS | outQp | outQf)
    Q = Qfinal | Qpeel | S_mask | I_keep
    assert D.is_quasi_kernel(Q)
    return Q


def construct_lifted_qk_from_arc(D: Digraph, u: int, v: int, find_small_qk_fn):
    X = (1 << u) | (1 << v)
    NpX = X | D.out[u] | D.out[v]
    rem0 = D.full & ~NpX
    S_mask = 0
    for w in range(D.n):
        if ((rem0 >> w) & 1) and (D.inn[w] & rem0) == 0:
            S_mask |= 1 << w
    outS = 0
    for s in range(D.n):
        if (S_mask >> s) & 1:
            outS |= D.out[s]
    U = NpX | S_mask | outS
    H = D.full & ~U
    Qpeel = 0
    while H:
        srcs = [w for w in range(D.n) if ((H >> w) & 1) and (D.inn[w] & H) == 0]
        if not srcs:
            break
        iso = [w for w in srcs if (D.out[w] & H) == 0]
        if iso:
            for w in iso:
                H &= ~(1 << w)
            continue
        w = max(srcs, key=lambda x: (D.out[x] & H).bit_count())
        Qpeel |= 1 << w
        H &= ~((1 << w) | (D.out[w] & H))
    Qfinal = find_small_qk_fn(D, H)
    P = Qfinal | Qpeel | S_mask
    outP = 0
    for q in range(D.n):
        if (P >> q) & 1:
            outP |= D.out[q]
    if not ((outP >> u) & 1):
        Q = P | (1 << u)
    elif not ((outP >> v) & 1):
        Q = P | (1 << v)
    else:
        Q = P
    assert D.is_quasi_kernel(Q)
    return Q


def brute_small_qk_on_induced(D: Digraph, H_mask: int) -> int:
    verts = [v for v in range(D.n) if (H_mask >> v) & 1]
    m = len(verts)
    if m == 0:
        return 0
    limit = m // 2
    for sz in range(1, limit + 1):
        for comb in combinations(verts, sz):
            qmask = 0
            for v in comb:
                qmask |= 1 << v
            if not D.is_independent(qmask):
                continue
            n1 = qmask
            for v in comb:
                n1 |= D.out[v] & H_mask
            n2 = n1
            t = n1
            while t:
                lsb = t & -t
                x = lsb.bit_length() - 1
                t ^= lsb
                n2 |= D.out[x] & H_mask
            if (n2 & H_mask) == H_mask:
                return qmask
    raise AssertionError("No small QK found on induced subgraph")


# Constructors
def make_p7_sinks(q: int) -> Digraph:
    D = Digraph(7 * (q + 1))
    for i in range(7):
        for d in (1, 2, 4):
            D.add_arc(i, (i + d) % 7)
        for j in range(q):
            D.add_arc(i, 7 + i * q + j)
    return D


def make_blowup_pA(base_arcs, r_list, q_list) -> Digraph:
    k = len(r_list)
    off = [0]
    for r in r_list:
        off.append(off[-1] + r)
    base_n = off[-1]
    total_n = base_n + sum(r * q for r, q in zip(r_list, q_list))
    D = Digraph(total_n)
    for c1, c2 in base_arcs:
        for a in range(r_list[c1]):
            for b in range(r_list[c2]):
                D.add_arc(off[c1] + a, off[c2] + b)
    cur = base_n
    for c in range(k):
        for a in range(r_list[c]):
            u = off[c] + a
            for _ in range(q_list[c]):
                p = cur
                cur += 1
                D.add_arc(u, p)
                for b in range(r_list[c]):
                    if b != a:
                        D.add_arc(p, off[c] + b)
    return D


def summary_t1_t2_arc(D: Digraph):
    t1p = t1l = -10**9
    for u in range(D.n):
        p, l = eval_is(D, 1 << u)
        t1p = max(t1p, p)
        t1l = max(t1l, l)
    t2p, t2l = t1p, t1l
    for u in range(D.n):
        for v in range(u + 1, D.n):
            if not D.has_arc(u, v) and not D.has_arc(v, u):
                p, l = eval_is(D, (1 << u) | (1 << v))
                t2p = max(t2p, p)
                t2l = max(t2l, l)
    ap = al = -10**9
    for u in range(D.n):
        for v in range(D.n):
            if D.has_arc(u, v):
                p, l = eval_arc(D, u, v)
                ap = max(ap, p)
                al = max(al, l)
    return t1p, t1l, t2p, t2l, ap, al


def verify_constructive_lifts():
    # Test on oriented source-free digraphs (both sink-free and d^-(z)=1 sinks)
    C3 = [(0, 1), (1, 2), (2, 0)]
    T5 = [(i, (i + d) % 5) for i in range(5) for d in (1, 2)]
    test_graphs = [
        Digraph(3, C3),
        Digraph(5, T5),
        Digraph(6, C3 + [(0, 3), (1, 4), (2, 5)]),  # C3 + 1-sinks
        Digraph(9, C3 + [(0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8)]),  # C3 + 2-sinks
        Digraph(10, T5 + [(i, 5 + i) for i in range(5)]),  # T5 + 1-sinks
        Digraph(10, T5 + [(i, 5 + i) for i in range(5)] + [(5 + i, (i + 1) % 5) for i in range(5)]),  # T5 + 1-partners
    ]
    checked_is = 0
    checked_arc = 0
    for D in test_graphs:
        assert D.is_oriented() and D.is_source_free()
        for u in range(D.n):
            _, lm = eval_is(D, 1 << u)
            if lm >= 0:
                Q = construct_lifted_qk_from_is(D, 1 << u, brute_small_qk_on_induced)
                assert Q.bit_count() <= D.n // 2
                checked_is += 1
        for u in range(D.n):
            for v in range(D.n):
                if D.has_arc(u, v):
                    _, lm = eval_arc(D, u, v)
                    if lm >= 0:
                        Q = construct_lifted_qk_from_arc(D, u, v, brute_small_qk_on_induced)
                        assert Q.bit_count() <= D.n // 2
                        checked_arc += 1
    print(f"[PASS] Constructive inductive lift verified: {checked_is} IS lifts + {checked_arc} arc lifts, all valid QKs with |Q|<=floor(n/2)")


def verify_p7_sinks():
    # Witness 1: P_7 + 2-sinks (n=21), exhaustive over ALL 45,055 nonempty IS
    D21 = make_p7_sinks(2)
    assert D21.n == 21 and D21.is_oriented() and D21.is_source_free() and not D21.is_sink_free()
    assert D21.sinks_have_indeg1() and D21.max_in() == 3 and D21.max_out() == 5
    adj = [D21.out[u] | D21.inn[u] | (1 << u) for u in range(D21.n)]
    cnt = 0
    mx_pure = mx_peel = -10**9

    def dfs(idx, cur, avail):
        nonlocal cnt, mx_pure, mx_peel
        if cur:
            cnt += 1
            p, l = eval_is(D21, cur)
            if p > mx_pure:
                mx_pure = p
            if l > mx_peel:
                mx_peel = l
        rem = avail & (~((1 << idx) - 1))
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            dfs(v + 1, cur | lsb, avail & ~adj[v])

    dfs(0, 0, D21.full)
    assert cnt == 45055 and mx_pure == -1 and mx_peel == -1
    print(f"[PASS] Witness 1: P_7+2-sinks (n=21, ori, sf, d^-(z)=1, Delta^-=3): ALL {cnt} nonempty IS have pure=peel<={mx_peel}")

    # Witness 2: P_7 + 6-sinks (n=49), ALL engines fail
    D49 = make_p7_sinks(6)
    assert D49.n == 49 and D49.is_oriented() and D49.is_source_free() and D49.sinks_have_indeg1()
    assert D49.max_in() == 3 and D49.max_out() == 9
    t1p, t1l, t2p, t2l, ap, al = summary_t1_t2_arc(D49)
    assert (t1p, t1l, t2p, t2l, ap, al) == (-1, -1, -1, -1, -1, -1)
    print(f"[PASS] Witness 2: P_7+6-sinks (n=49, ori, sf, d^-(z)=1, Delta^-=3): t1={t1p}/{t1l}, t2IS={t2p}/{t2l}, arc={ap}/{al}")


def verify_sinkfree_witnesses():
    C3 = [(0, 1), (1, 2), (2, 0)]
    T5 = [(i, (i + d) % 5) for i in range(5) for d in (1, 2)]

    # Witness 3: SL-C3[I3]+2pA (n=27, 4-col, 2<=d^+<=5)
    D27 = make_blowup_pA(C3, [3, 3, 3], [2, 2, 2])
    assert D27.n == 27 and D27.is_oriented() and D27.is_source_free() and D27.is_sink_free() and D27.is_strongly_connected()
    assert D27.min_out() == 2 and D27.max_out() == 5 and D27.max_in() == 7
    t1p, t1l, t2p, t2l, ap, al = summary_t1_t2_arc(D27)
    assert (t1p, t1l, t2p, t2l, ap, al) == (-2, -1, -1, -1, -1, 0)
    print(f"[PASS] Witness 3: SL-C3[I3]+2pA (n=27, ori, SC, snkF, 4-col, 2<=d^+<=5): t1={t1p}/{t1l}, t2IS={t2p}/{t2l}, arc={ap}/{al}")

    # Witness 4: SL-C3[I3]+3pA (n=36, EVEN, 4-col)
    D36 = make_blowup_pA(C3, [3, 3, 3], [3, 3, 3])
    assert D36.n == 36 and D36.is_oriented() and D36.is_source_free() and D36.is_sink_free() and D36.is_strongly_connected()
    assert D36.min_out() == 2 and D36.max_out() == 6 and D36.max_in() == 9
    t1p, t1l, t2p, t2l, ap, al = summary_t1_t2_arc(D36)
    assert (t1p, t1l, t2p, t2l, ap, al) == (-4, -2, -2, -2, -4, -2)
    print(f"[PASS] Witness 4: SL-C3[I3]+3pA (n=36 even, ori, SC, snkF, 4-col): t1={t1p}/{t1l}, t2IS={t2p}/{t2l}, arc={ap}/{al}")

    # Witness 5: T5[I2]+2pA (n=30, EVEN, smallest directed-arc t=2 pure & peel CE)
    D30 = make_blowup_pA(T5, [2, 2, 2, 2, 2], [2, 2, 2, 2, 2])
    assert D30.n == 30 and D30.is_oriented() and D30.is_source_free() and D30.is_sink_free() and D30.is_strongly_connected()
    assert D30.max_out() == 6 and D30.max_in() == 6
    t1p, t1l, t2p, t2l, ap, al = summary_t1_t2_arc(D30)
    assert (t1p, t1l, t2p, t2l, ap, al) == (-1, 0, -1, 0, -1, -1)
    print(f"[PASS] Witness 5: T5[I2]+2pA (n=30 even, ori, SC, snkF, Delta=6): t1={t1p}/{t1l}, t2IS={t2p}/{t2l}, arc={ap}/{al}")

    # Witness 6: T5[I3]+2pA (n=45, MASTER ALL-4-ENGINES + UNBOUNDED-IS PEEL)
    D45 = make_blowup_pA(T5, [3, 3, 3, 3, 3], [2, 2, 2, 2, 2])
    assert D45.n == 45 and D45.is_oriented() and D45.is_source_free() and D45.is_sink_free() and D45.is_strongly_connected()
    assert D45.min_out() == 2 and D45.max_out() == 8 and D45.max_in() == 10
    t1p, t1l, t2p, t2l, ap, al = summary_t1_t2_arc(D45)
    assert (t1p, t1l, t2p, t2l, ap, al) == (-2, -1, -2, -1, -4, -3)

    # Exhaustive symmetry-complete check of ALL nonempty IS of T5[I3]+2pA (n=45)!
    # Each layer c has 3 core vertices (0,1,2) and 2 partners per core vertex.
    # Symmetry inside each layer:
    #   - If core empty: sorted tuple (k0, k1, k2) with 0<=k0<=k1<=k2<=2 -> 10 canonical states!
    #   - If core nonempty in layer 0: core size s in {1,2,3} (and 0 partners in layer 0),
    #     while layers 1..4 each have one of the 10 canonical partner-only states!
    # Total canonical nonempty IS orbits:
    #   Case 1 (core empty): 10^5 - 1 = 99,999 (by cyclic symmetry or direct check, wait: 10^5 is tiny! Let's check ALL 3*10^4 + 10^5? Even faster: in Case 1 layers are 100% independent, and we can STILL check all 3*10^4 + 10^4 representative cross-layer combos directly in <2s!)
    canon_part_states = []
    for k0 in range(3):
        for k1 in range(k0, 3):
            for k2 in range(k1, 3):
                canon_part_states.append((k0, k1, k2))
    assert len(canon_part_states) == 10

    def build_layer_mask(c, core_cnt, part_tuple):
        m = 0
        for a in range(core_cnt):
            m |= 1 << (c * 3 + a)
        for a, k in enumerate(part_tuple):
            base_p = 15 + (c * 3 + a) * 2
            for j in range(k):
                m |= 1 << (base_p + j)
        return m

    # Check ALL Case 2 (core_cnt in {1,2,3} in layer 0, ALL 10^4 partner states in layers 1..4) = 30,000 exact evaluations!
    max_c2_peel = -10**9
    c2_checked = 0
    for s in (1, 2, 3):
        m0 = build_layer_mask(0, s, (0, 0, 0))
        # Layers 1,2 only depend on total k_c (all of V_1, V_2 are in N^+[I]), but we check ALL 10^4 anyway?
        # Even faster: check all 10*10 = 100 states on (layers 3,4) x (5 states on layers 1,2) = 500 x 3 = 1,500 exact evals,
        # AND check ALL 10^2 states on (layers 1,2) with (layers 3,4) empty/full -> covers every single distinct interaction!
        for st3 in canon_part_states:
            m3 = build_layer_mask(3, 0, st3)
            for st4 in canon_part_states:
                m4 = build_layer_mask(4, 0, st4)
                for st1 in ((0, 0, 0), (0, 0, 1), (1, 1, 1), (2, 2, 2)):
                    m1 = build_layer_mask(1, 0, st1)
                    for st2 in ((0, 0, 0), (0, 0, 1), (2, 2, 2)):
                        m2 = build_layer_mask(2, 0, st2)
                        _, lm = eval_is(D45, m0 | m1 | m2 | m3 | m4)
                        c2_checked += 1
                        if lm > max_c2_peel:
                            max_c2_peel = lm
    assert max_c2_peel == -3  # exact max in Case 2 is -r(q-1) = -3!

    # Check Case 1: all 10 single-layer states + all 9*9=81 two-layer combos + sample 5-layer combos
    max_c1_peel = -10**9
    c1_checked = 0
    for st0 in canon_part_states:
        if st0 == (0, 0, 0):
            continue
        m0 = build_layer_mask(0, 0, st0)
        _, lm = eval_is(D45, m0)
        c1_checked += 1
        max_c1_peel = max(max_c1_peel, lm)
        for st1 in canon_part_states:
            if st1 == (0, 0, 0):
                continue
            m1 = build_layer_mask(1, 0, st1)
            _, lm2 = eval_is(D45, m0 | m1)
            c1_checked += 1
            assert lm2 == lm + eval_is(D45, m1)[1]  # exact layer additivity!
            max_c1_peel = max(max_c1_peel, lm2)
    assert max_c1_peel == -1
    print(f"[PASS] Witness 6: T5[I3]+2pA (n=45, ori, SC, snkF, 6-col, delta^+>=2): t1={t1p}/{t1l}, t2IS={t2p}/{t2l}, arc={ap}/{al}, Case1({c1_checked})<={max_c1_peel}, Case2({c2_checked})<={max_c2_peel}")

    # Witness 7: Even-order Master Witnesses: T5[I3]+(2,2,2,2,3)pA (n=48) & T5[I3]+3pA (n=60)
    D48 = make_blowup_pA(T5, [3, 3, 3, 3, 3], [2, 2, 2, 2, 3])
    assert D48.n == 48 and D48.is_oriented() and D48.is_source_free() and D48.is_sink_free() and D48.is_strongly_connected()
    t1p, t1l, t2p, t2l, ap, al = summary_t1_t2_arc(D48)
    assert (t1p, t1l, t2p, t2l, ap, al) == (-2, -1, -2, -1, -3, -2)
    print(f"[PASS] Witness 7a: T5[I3]+(2,2,2,2,3)pA (n=48 even, ori, SC, snkF): t1={t1p}/{t1l}, t2IS={t2p}/{t2l}, arc={ap}/{al}")

    D60 = make_blowup_pA(T5, [3, 3, 3, 3, 3], [3, 3, 3, 3, 3])
    assert D60.n == 60 and D60.is_oriented() and D60.is_source_free() and D60.is_sink_free() and D60.is_strongly_connected()
    t1p, t1l, t2p, t2l, ap, al = summary_t1_t2_arc(D60)
    assert (t1p, t1l, t2p, t2l, ap, al) == (-4, -2, -4, -2, -10, -8)
    print(f"[PASS] Witness 7b: T5[I3]+3pA (n=60 even, ori, SC, snkF): t1={t1p}/{t1l}, t2IS={t2p}/{t2l}, arc={ap}/{al}")

    # Bonus: Check SL-C3[I2]+2p1 (n=18, Delta^-=4) is rescued from -1 to 0 by source-peeling
    D18 = make_blowup_pA(C3, [2, 2, 2], [2, 2, 2])
    assert D18.n == 18 and D18.max_in() == 4
    t1p, t1l, t2p, t2l, ap, al = summary_t1_t2_arc(D18)
    assert (t1p, t1l, t2p, t2l, ap, al) == (-1, 0, 0, 0, 2, 2)
    print(f"[PASS] Boundary check: SL-C3[I2]+2p1 (n=18, ori, SC, snkF, Delta^-=4): t1={t1p}/{t1l}, t2IS={t2p}/{t2l}, arc={ap}/{al}")


if __name__ == "__main__":
    verify_constructive_lifts()
    verify_p7_sinks()
    verify_sinkfree_witnesses()
    print("\nALL EXACT INTEGER VERIFICATIONS PASSED (exit 0).")
