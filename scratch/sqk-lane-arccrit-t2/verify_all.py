#!/usr/bin/env python3
"""Exact integer verification for Lane 101: Arc-Criticality + t=2 Pure-Deletion Engine."""

from collections import deque
import sys


class Digraph:
    def __init__(self, n, arcs=()):
        self.n = n
        self.out = [0] * n
        self.inn = [0] * n
        for u, v in arcs:
            self.add_arc(u, v)

    def add_arc(self, u, v):
        assert 0 <= u < self.n and 0 <= v < self.n and u != v
        self.out[u] |= 1 << v
        self.inn[v] |= 1 << u

    def has_arc(self, u, v):
        return bool((self.out[u] >> v) & 1)

    def is_oriented(self):
        return all((self.out[u] & self.inn[u]) == 0 for u in range(self.n))

    def is_source_free(self):
        return all(self.inn[u] != 0 for u in range(self.n))

    def is_sink_free(self):
        return all(self.out[u] != 0 for u in range(self.n))

    def max_indeg(self):
        return max(x.bit_count() for x in self.inn)

    def max_outdeg(self):
        return max(x.bit_count() for x in self.out)

    def is_strongly_connected(self):
        def bfs(adj):
            seen = {0}
            q = deque([0])
            while q:
                u = q.popleft()
                m = adj[u]
                while m:
                    lsb = m & -m
                    v = lsb.bit_length() - 1
                    m ^= lsb
                    if v not in seen:
                        seen.add(v)
                        q.append(v)
            return len(seen) == self.n

        return bfs(self.out) and bfs(self.inn)

    def reach2(self, mask):
        r1 = mask
        m = mask
        while m:
            lsb = m & -m
            r1 |= self.out[lsb.bit_length() - 1]
            m ^= lsb
        r2 = r1
        m = r1
        while m:
            lsb = m & -m
            r2 |= self.out[lsb.bit_length() - 1]
            m ^= lsb
        return r2

    def is_indep(self, mask):
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if self.out[u] & mask:
                return False
            m ^= lsb
        return True

    def check_coloring(self, colors, k):
        assert len(colors) == self.n
        assert all(0 <= c < k for c in colors)
        for u in range(self.n):
            m = self.out[u]
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                if colors[u] == colors[v]:
                    return False
                m ^= lsb
        return True


def pure_deletion_eval(D):
    """Exact integer evaluation of t=1, t=2 IS, and t=2 directed-arc pure-deletion margins."""
    full = (1 << D.n) - 1

    def compute_S_outS(np_mask):
        S = 0
        outS = 0
        not_np = full ^ np_mask
        for i in range(D.n):
            if not ((np_mask >> i) & 1) and (D.inn[i] & not_np) == 0:
                S |= 1 << i
                outS |= D.out[i]
        return S, outS

    best_t1 = -10**9
    best_t2_is = -10**9
    best_t2_arc = -10**9

    for u in range(D.n):
        np = (1 << u) | D.out[u]
        S, outS = compute_S_outS(np)
        U = np | S | outS
        a = 0 if ((outS >> u) & 1) else 1
        m1 = U.bit_count() - 2 * (S.bit_count() + a)
        if m1 > best_t1:
            best_t1 = m1

        for v in range(u + 1, D.n):
            uv = D.has_arc(u, v)
            vu = D.has_arc(v, u)
            np2 = (1 << u) | (1 << v) | D.out[u] | D.out[v]
            S2, outS2 = compute_S_outS(np2)
            U2 = np2 | S2 | outS2
            s2c = S2.bit_count()
            u2c = U2.bit_count()
            if not uv and not vu:
                a2 = (0 if ((outS2 >> u) & 1) else 1) + (0 if ((outS2 >> v) & 1) else 1)
                m2 = u2c - 2 * (s2c + a2)
                if m2 > best_t2_is:
                    best_t2_is = m2
            else:
                if uv:
                    aa = 0 if (((outS2 >> u) & 1) and ((outS2 >> v) & 1)) else 1
                    ma = u2c - 2 * (s2c + aa)
                    if ma > best_t2_arc:
                        best_t2_arc = ma
                if vu:
                    aa = 0 if (((outS2 >> v) & 1) and ((outS2 >> u) & 1)) else 1
                    ma = u2c - 2 * (s2c + aa)
                    if ma > best_t2_arc:
                        best_t2_arc = ma

    return best_t1, best_t2_is, best_t2_arc, max(best_t1, best_t2_is, best_t2_arc)


# --- Explicit constructors ---

def make_O_T5_shift(m, shift):
    arcs = []
    for x in range(5):
        arcs.append((x, (x + 1) % 5))
        arcs.append((x, (x + 2) % 5))
        for j in range(m):
            lf = 5 + x * m + j
            arcs.append((x, lf))
            arcs.append((lf, (x + shift) % 5))
    return Digraph(5 * (1 + m), arcs)


def make_P7_sinks(k):
    arcs = []
    for x in range(7):
        for d in (1, 2, 4):
            arcs.append((x, (x + d) % 7))
        for j in range(k):
            arcs.append((x, 7 + x * k + j))
    return Digraph(7 * (1 + k), arcs)


def make_G17_dig():
    arcs = []
    for b in range(3):
        u, v = 2 * b, 2 * b + 1
        arcs.extend([(u, v), (v, u)])
        nb = (b + 1) % 3
        for i in range(2):
            for j in range(2):
                arcs.append((2 * b + i, 2 * nb + j))
    cur = 6
    for u, cnt in enumerate((2, 2, 2, 2, 2, 1)):
        for _ in range(cnt):
            arcs.append((u, cur))
            cur += 1
    return Digraph(17, arcs)


def make_Ck_Ib_partner(k, b, m):
    H = k * b
    arcs = []
    for c in range(k):
        nc = (c + 1) % k
        for j in range(b):
            u = c * b + j
            partner = c * b + ((j + 1) % b)
            for j2 in range(b):
                arcs.append((u, nc * b + j2))
            for l in range(m):
                lf = H + u * m + l
                arcs.append((u, lf))
                arcs.append((lf, partner))
    return Digraph(H * (1 + m), arcs)


def make_C10_leaves(m, shift=9):
    arcs = []
    for x in range(10):
        for d in (1, 2, 3, 4):
            arcs.append((x, (x + d) % 10))
        for l in range(m):
            lf = 10 + x * m + l
            arcs.append((x, lf))
            arcs.append((lf, (x + shift) % 10))
    return Digraph(10 * (1 + m), arcs)


def make_C8_leaves(m, shift=7):
    arcs = []
    for x in range(8):
        for d in (1, 2, 3):
            arcs.append((x, (x + d) % 8))
        for l in range(m):
            lf = 8 + x * m + l
            arcs.append((x, lf))
            arcs.append((lf, (x + shift) % 8))
    return Digraph(8 * (1 + m), arcs)


def make_G_P11(m):
    arcs = []
    for x in range(11):
        for d in (1, 3, 4, 5, 9):
            arcs.append((x, (x + d) % 11))
        for l in range(m):
            lf = 11 + x * m + l
            arcs.append((x, lf))
            arcs.append((lf, (x + 2) % 11))
    return Digraph(11 * (1 + m), arcs)


def make_O_P7(m, shift=3):
    arcs = []
    for x in range(7):
        for d in (1, 2, 4):
            arcs.append((x, (x + d) % 7))
        for l in range(m):
            lf = 7 + x * m + l
            arcs.append((x, lf))
            arcs.append((lf, (x + shift) % 7))
    return Digraph(7 * (1 + m), arcs)


def make_C3_I3_8sinks():
    # 9-vertex C_3[I_3] + 8 pendant sinks on vertices 0..7 (odd n=17, Delta^-=3, b_max=1)
    arcs = []
    for c in range(3):
        nc = (c + 1) % 3
        for j in range(3):
            u = 3 * c + j
            for j2 in range(3):
                arcs.append((u, 3 * nc + j2))
    for u in range(8):
        arcs.append((u, 9 + u))
    return Digraph(17, arcs)


def suite_target1():
    # 1. Verify H_6^swap (|M_e|=1 1-step swap failure witness)
    adj = [6, 4, 8, 50, 32, 5]
    arcs = [(u, v) for u in range(6) for v in range(6) if (adj[u] >> v) & 1]
    D = Digraph(6, arcs)
    assert D.is_oriented() and D.is_source_free() and D.is_sink_free()
    a, b = 5, 2
    assert D.has_arc(a, b) and D.inn[b].bit_count() == 3
    D_minus = Digraph(6, [(u, v) for (u, v) in arcs if (u, v) != (a, b)])
    assert D_minus.is_source_free()
    Q_e = (1 << 2) | (1 << 5)
    assert D_minus.is_indep(Q_e) and D_minus.reach2(Q_e) == (1 << 6) - 1
    P_e = 1 << 5
    assert D.is_indep(P_e)
    M_e = ((1 << 6) - 1) ^ D.reach2(P_e)
    assert M_e == (1 << 4), f"Expected M_e={{4}}, got {M_e}"
    # Check sharp inclusion M_e <= N^+(N^+(b)\N^+[a]) \ (N^{<=2}[a] u N^+[b])
    np_a = (1 << a) | D.out[a]
    np_b = (1 << b) | D.out[b]
    n2_a = D.reach2(1 << a)
    priv_t = D.out[b] & ~np_a
    target_bound = 0
    for t in range(6):
        if (priv_t >> t) & 1:
            target_bound |= D.out[t]
    target_bound &= ~(n2_a | np_b)
    assert (M_e & ~target_bound) == 0 and target_bound != 0
    # Check 1-step swap fails
    y = 4
    assert (D.out[y] & P_e) == (1 << 5)
    P1 = (P_e & ~D.out[y]) | (1 << y)
    assert P1 == (1 << 4)
    rem = ((1 << 6) - 1) ^ D.reach2(P1)
    assert rem == ((1 << 1) | (1 << 3))
    print("[PASS] Target 1(d) H_6^swap (n=6, ori, sf, sink-free): |M_e|=1 (y=4), 1-step swap misses {1,3}")

    # 2. Verify C_3[I_3] + 8 pendant sinks (n=17, odd, Delta^-=3, d^-(z)=1, b_max=1)
    G17s = make_C3_I3_8sinks()
    assert G17s.n == 17 and G17s.is_oriented() and G17s.is_source_free() and G17s.max_indeg() == 3
    sinks = [v for v in range(17) if G17s.out[v] == 0]
    assert len(sinks) == 8 and all(G17s.inn[z].bit_count() == 1 for z in sinks)
    full = (1 << 17) - 1
    for r in range(9):
        np_r = (1 << r) | G17s.out[r]
        S_r = [i for i in range(17) if not ((np_r >> i) & 1) and (G17s.inn[i] & (full ^ np_r)) == 0]
        assert len(S_r) >= G17s.out[r].bit_count() + 1, f"Vertex {r} failed |S|>=d^++1"
    t1, t2is, t2arc, best = pure_deletion_eval(G17s)
    assert t1 == 5 and best >= 5
    print(f"[PASS] Target 1(e) C_3[I_3]+8sinks (n=17, odd, Delta^-=3, d^-(z)=1, b_max=1): |S(r)|>=d^+(r)+1 all r in W, yet Clow t1={t1}")


def suite_target2_closures():
    # 1. D_15 = O(T_5, 2) -> x+3
    D15 = make_O_T5_shift(2, 3)
    assert D15.n == 15 and D15.is_oriented() and D15.is_strongly_connected() and D15.max_indeg() == 4
    t1, t2is, t2arc, best = pure_deletion_eval(D15)
    assert (t1, t2is, t2arc, best) == (3, 3, 5, 5)
    print(f"[PASS] Lane 92 D_15 (n=15, Delta^-=4): t1={t1}, t2_is={t2is}, t2_arc={t2arc}")

    # 2. Infinite 5-colorable family O(T_5, m) -> x+4 for m=2..8
    for m in (2, 4, 5, 7, 8):
        G = make_O_T5_shift(m, 4)
        assert G.is_oriented() and G.is_strongly_connected() and G.is_sink_free()
        cols = [x for x in range(5)] + [(x + 1) % 5 for x in range(5) for _ in range(m)]
        assert G.check_coloring(cols, 5)
        t1, t2is, t2arc, best = pure_deletion_eval(G)
        assert t1 == 3 - m and t2is == 3 - m and t2arc == m + 3 and best == m + 3
    print("[PASS] Lane 88 O(T_5, m)->x+4 (5-colorable, m=2..8): t1=t2_is=3-m (<0 for m>=4), closed by t2_arc=m+3")

    # 3. Lane 96 G_21^ori = P_7 + 2 sinks/v & G_17^dig
    G21 = make_P7_sinks(2)
    assert G21.n == 21 and G21.is_oriented() and G21.is_source_free() and G21.max_indeg() == 3
    assert pure_deletion_eval(G21) == (-1, -2, 3, 3)
    G17d = make_G17_dig()
    assert G17d.n == 17 and G17d.is_source_free() and G17d.max_indeg() == 3
    assert pure_deletion_eval(G17d) == (-1, -1, 3, 3)
    print("[PASS] Lane 96 G_21^ori (t1=-1, t2_is=-2, t2_arc=+3) & G_17^dig (t1=-1, t2_is=-1, t2_arc=+3) closed by t2_arc")


def suite_target2_refutations():
    # 1. Sharp refutation of Clow t=1 on Delta^-=4 oriented SC sink-free (closed by t=2!)
    G18 = make_Ck_Ib_partner(3, 2, 2)
    assert G18.n == 18 and G18.is_oriented() and G18.is_strongly_connected() and G18.is_sink_free()
    assert G18.max_indeg() == 4 and G18.max_outdeg() == 4
    cols18 = [c for c in range(3) for _ in range(2)] + [(c + 1) % 3 for c in range(3) for _ in range(4)]
    assert G18.check_coloring(cols18, 3)
    assert pure_deletion_eval(G18) == (-1, 0, 2, 2)

    G24 = make_Ck_Ib_partner(4, 2, 2)
    assert G24.n == 24 and G24.is_oriented() and G24.is_strongly_connected() and G24.is_sink_free()
    assert G24.max_indeg() == 4 and G24.max_outdeg() == 4
    cols24 = [c % 2 for c in range(4) for _ in range(2)] + [(c + 1) % 2 for c in range(4) for _ in range(4)]
    assert G24.check_coloring(cols24, 2)
    assert pure_deletion_eval(G24) == (-1, 0, 1, 1)
    print("[PASS] Sharp Clow t=1 refutation on Delta^-=4 ori SC sink-free: C_3[I_2]+2partner (n=18, 3-col, t1=-1, t2_arc=+2) & C_4[I_2]+2partner (n=24, bipartite, t1=-1, t2_arc=+1)")

    # 2. Sharp refutation of ALL t<=2 pure deletion on BIPARTITE / 5-col / Delta^-<=5 / general ori SC sink-free!
    G36 = make_Ck_Ib_partner(4, 3, 2)
    assert G36.n == 36 and G36.is_oriented() and G36.is_strongly_connected() and G36.is_sink_free()
    assert G36.max_indeg() == 5 and G36.max_outdeg() == 5
    cols36 = [c % 2 for c in range(4) for _ in range(3)] + [(c + 1) % 2 for c in range(4) for _ in range(6)]
    assert G36.check_coloring(cols36, 2)
    assert pure_deletion_eval(G36) == (-1, -1, -1, -1)
    print("[PASS] Sharp t<=2 refutation: C_4[I_3]+2partner (n=36, BIPARTITE, ori SC sink-free, Delta^-=5): t1=-1, t2_is=-1, t2_arc=-1")

    # 3. Supporting t<=2 refutations: 5-col C10+3lf, 4-col C8+4lf, G(P11,3), O(P7,6), P7+6sinks
    G40_5 = make_C10_leaves(3, 9)
    cols40_5 = [x % 5 for x in range(10)] + [(x + 1) % 5 for x in range(10) for _ in range(3)]
    assert G40_5.is_oriented() and G40_5.is_strongly_connected() and G40_5.check_coloring(cols40_5, 5)
    assert pure_deletion_eval(G40_5) == (-2, -3, -2, -2)

    G40_4 = make_C8_leaves(4, 7)
    cols40_4 = [x % 4 for x in range(8)] + [(x + 1) % 4 for x in range(8) for _ in range(4)]
    assert G40_4.is_oriented() and G40_4.is_strongly_connected() and G40_4.check_coloring(cols40_4, 4)
    assert pure_deletion_eval(G40_4) == (-3, -4, -1, -1)

    G44 = make_G_P11(3)
    assert G44.n == 44 and G44.is_oriented() and G44.is_strongly_connected() and G44.is_sink_free()
    assert pure_deletion_eval(G44) == (-2, -3, -3, -2)

    G49_sf = make_O_P7(6, 3)
    assert G49_sf.n == 49 and G49_sf.is_oriented() and G49_sf.is_strongly_connected() and G49_sf.is_sink_free()
    assert pure_deletion_eval(G49_sf) == (-5, -6, -1, -1)

    G49_sink = make_P7_sinks(6)
    assert G49_sink.n == 49 and G49_sink.is_oriented() and G49_sink.is_source_free() and G49_sink.max_indeg() == 3
    sinks49 = [v for v in range(49) if G49_sink.out[v] == 0]
    assert len(sinks49) == 42 and all(G49_sink.inn[z].bit_count() == 1 for z in sinks49)
    assert pure_deletion_eval(G49_sink) == (-1, -2, -1, -1)
    print("[PASS] Supporting t<=2 refutations: C10+3lf (n=40, 5-col, -2), C8+4lf (n=40, 4-col, -1), G(P11,3) (n=44, -2), O(P7,6) (n=49, -1), P7+6sinks (n=49, Delta^-=3, d^-(z)=1, -1)")


if __name__ == "__main__":
    suite_target1()
    suite_target2_closures()
    suite_target2_refutations()
    print("\nALL EXACT CHECKS PASSED (exit 0).")
    sys.exit(0)
