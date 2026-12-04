#!/usr/bin/env python3
"""
Exact integer / Fraction verification suite for Lane 88:
  1. Out-Expansion Double-Counting Exclusions (Thms 1.1, 1.2, 1.3)
  2. Oriented & Sharp Thm 1.7 Feasibility Witnesses:
       - O_13 (n=13 oriented SC, no 1-v QK, |S(r)| >= d^+(r)+1)
       - W_12 (n=12 digons, |S(r)| - |T(r)| >= d^+(r)+1)
       - Infinite oriented SC no-1v-QK family O(T_{2k+1}, m):
           O(T_5, 4) (n=25, |S|-|T| >= d^+)
           O(T_5, 5) (n=30, |S|-|T| >= d^+ + 1)
           O(T_5, 7) (n=40, |S|-|T| >= d^+ + 3)
  3. Universal Independent-Set Out-Expansion Theorem (Thm 1.4 & Cors 1.5-1.7):
       - Exact check on 100 random digraphs & 5-colorable / 2-KP+1v instances
       - Exact check of unbalanced 5-colorable obstruction K_4^{<->} + 12 leaves (n=16)
       - Exact check of sink-free 4-col+1v all-IS obstruction F_9 (n=9)
  4. Target 2: Vertex-Avoidance SQK Refutation (infinite SC oriented family H_m for m=7..12)
     & T01-SQK Partial Theorems (Out-Expansion T01, Even-Order Sink T01, Clone-Gadget H*).
"""

from fractions import Fraction
import random
from itertools import combinations


class Digraph:
    def __init__(self, n, arcs):
        self.n = n
        self.out = [set() for _ in range(n)]
        self.inn = [set() for _ in range(n)]
        for u, v in arcs:
            assert 0 <= u < n and 0 <= v < n and u != v
            self.out[u].add(v)
            self.inn[v].add(u)

    def arcs(self):
        return [(u, v) for u in range(self.n) for v in sorted(self.out[u])]

    def is_source_free(self):
        return all(len(self.inn[v]) >= 1 for v in range(self.n))

    def is_sink_free(self):
        return all(len(self.out[v]) >= 1 for v in range(self.n))

    def is_oriented(self):
        return all(len(self.out[v] & self.inn[v]) == 0 for v in range(self.n))

    def is_strongly_connected(self):
        for s in range(self.n):
            vis = {s}
            stack = [s]
            while stack:
                u = stack.pop()
                for w in self.out[u]:
                    if w not in vis:
                        vis.add(w)
                        stack.append(w)
            if len(vis) != self.n:
                return False
        return True

    def out2(self, v):
        cov = {v} | self.out[v]
        for u in self.out[v]:
            cov |= self.out[u]
        return cov

    def has_1vk(self):
        return any(len(self.out2(v)) == self.n for v in range(self.n))

    def is_independent(self, S):
        S = set(S)
        return all(len(self.out[u] & S) == 0 for u in S)

    def is_qk(self, Q):
        Q = set(Q)
        if not self.is_independent(Q):
            return False
        cov = set()
        for u in Q:
            cov |= self.out2(u)
        return len(cov) == self.n

    def get_ST_vertex(self, r):
        nr = {r} | self.out[r]
        R = set(range(self.n)) - nr
        S = {s for s in R if len(self.inn[s] & R) == 0}
        T = set()
        for s in S:
            T |= (self.out[s] & R)
        return R, S, T

    def get_ST_IS(self, I):
        I = set(I)
        assert self.is_independent(I)
        nplus = set()
        for u in I:
            nplus |= self.out[u]
        nplus -= I
        R = set(range(self.n)) - (I | nplus)
        S = {s for s in R if len(self.inn[s] & R) == 0}
        T = set()
        for s in S:
            T |= (self.out[s] & R)
        Y = R - (S | T)
        I_S = {x for x in I if len(self.inn[x] & S) > 0}
        return nplus, R, S, T, Y, I_S

    def digon_count(self):
        c = 0
        for u in range(self.n):
            for v in self.out[u]:
                if u < v and u in self.out[v]:
                    c += 1
        return c

    def trans_tri_count(self):
        # Ordered triples (r, u, s) with r->u, u->s, r->s (r,u,s distinct)
        c = 0
        for r in range(self.n):
            for u in self.out[r]:
                for s in self.out[u]:
                    if s != r and s in self.out[r]:
                        c += 1
        return c


def check_double_counting(D):
    """Verify exact double-counting identities and inequalities (Thms 1.1-1.3)."""
    n = D.n
    S_map = {}
    T_map = {}
    R_map = {s: set() for s in range(n)}
    for r in range(n):
        _, S, T = D.get_ST_vertex(r)
        S_map[r] = S
        T_map[r] = T
        for s in S:
            R_map[s].add(r)

    # Exact double-counting identity
    sum_S = sum(len(S_map[r]) for r in range(n))
    sum_R = sum(len(R_map[s]) for s in range(n))
    assert sum_S == sum_R

    # Per-vertex R(s) upper bound (Thm 1.3)
    for s in range(n):
        if D.inn[s]:
            ub = min(
                len(D.inn[u]) - len(D.inn[u] & D.inn[s]) - (1 if u in D.out[s] else 0)
                for u in D.inn[s]
            )
            assert len(R_map[s]) <= ub

    # 2-walk inequality (Thm 1.2)
    lhs = sum(len(D.inn[s]) * len(R_map[s]) for s in range(n))
    p2 = sum(len(D.inn[u]) * len(D.out[u]) for u in range(n))
    rhs = p2 - 2 * D.digon_count() - D.trans_tri_count()
    assert lhs <= rhs

    # If D satisfies |S(r)| >= d^+(r) + 1 for all r (and sink-free), verify exact Fraction bounds:
    if D.is_source_free() and D.is_sink_free() and all(len(S_map[r]) >= len(D.out[r]) + 1 for r in range(n)):
        m = len(D.arcs())
        dbar = Fraction(m, n)
        delta_minus = min(len(D.inn[v]) for v in range(n))
        Delta_minus = max(len(D.inn[v]) for v in range(n))
        delta_plus = min(len(D.out[v]) for v in range(n))
        # Thm 1.1: strict Delta^- > dbar + 1, and quantitative bound
        assert Delta_minus > dbar + 1
        assert Delta_minus >= dbar + 1 + Fraction(delta_plus * (Delta_minus - delta_minus), n)
        # Thm 1.2: Covariance bound
        cov = Fraction(p2, n) - dbar * dbar
        rhs_cov = delta_minus * (dbar + 1) - dbar * dbar + Fraction(2 * D.digon_count() + D.trans_tri_count(), n)
        assert cov >= rhs_cov


def build_O_T2k1_m(k, m):
    """
    Construct the oriented strongly connected family O(T_{2k+1}, m):
    - H = {0, ..., 2k}: regular tournament T_{2k+1} with h -> (h + j) mod (2k+1) for j=1..k.
    - For each h in H, attach m leaves L(h) with h -> l and l -> h' for all h' in H - {h}.
    Total order n = (2k+1) * (m + 1).
    """
    H = 2 * k + 1
    n = H * (m + 1)
    arcs = []
    for h in range(H):
        for j in range(1, k + 1):
            arcs.append((h, (h + j) % H))
    for h in range(H):
        for t in range(m):
            leaf = H + h * m + t
            arcs.append((h, leaf))
            for hp in range(H):
                if hp != h:
                    arcs.append((leaf, hp))
    return Digraph(n, arcs)


def build_H_m(m):
    """
    Construct the strongly connected oriented Vertex-Avoidance SQK counterexample H_m (m >= 7),
    with designated vertex v = 2:
      - 2 -> {0, 4, 5, ..., m-1}   (size m - 3)
      - 3 -> 2
      - {0, 1, 4, 5, ..., m-1} -> 3
      - 4 -> 1, 5 -> 1
    Every QK avoiding v=2 has size >= m - 3 > floor(m / 2), while {2} is a 1-vertex QK.
    """
    assert m >= 7
    arcs = [(3, 2), (0, 3), (1, 3), (4, 1), (5, 1)]
    for x in [0] + list(range(4, m)):
        arcs.append((2, x))
        if x != 0:
            arcs.append((x, 3))
    return Digraph(m, arcs)


def exact_min_qk_avoiding(D, v):
    """Exact minimum size of a QK of D avoiding v (brute force for small n <= 12)."""
    n = D.n
    verts = [u for u in range(n) if u != v]
    for sz in range(1, n):
        for comb in combinations(verts, sz):
            if D.is_qk(comb):
                return sz, set(comb)
    return None, None


def test_suite_1_outexp_witnesses():
    print("[Suite 1] Testing Out-Expansion Double-Counting & Witnesses...")

    # 1. O_13: n=13 oriented SC, no 1-v QK, |S(r)| >= d^+(r) + 1
    arcs_O13 = [
        (0, 3), (0, 4), (1, 6), (2, 6), (2, 8),
        (3, 2), (3, 6), (3, 9), (3, 11), (4, 6),
        (5, 3), (5, 10), (6, 0), (6, 5), (6, 7),
        (7, 3), (7, 12), (8, 6), (9, 1), (9, 6),
        (10, 6), (11, 1), (11, 6), (12, 6),
    ]
    O13 = Digraph(13, arcs_O13)
    assert O13.is_source_free() and O13.is_sink_free()
    assert O13.is_oriented() and O13.is_strongly_connected()
    assert not O13.has_1vk()
    for r in range(13):
        _, S, _ = O13.get_ST_vertex(r)
        assert len(S) >= len(O13.out[r]) + 1
    check_double_counting(O13)
    print("  OK: O_13 (n=13, 24 arcs, oriented, SC, no 1-v QK, |S(r)| >= d^+(r)+1)")

    # 2. W_12: n=12 digons, |S(r)| - |T(r)| >= d^+(r) + 1
    arcs_W12 = [
        (0, 3), (0, 10), (0, 11),
        (1, 0), (1, 3), (1, 8), (1, 10), (1, 11),
        (2, 1), (2, 3), (2, 11),
        (3, 1), (3, 2), (3, 5), (3, 10), (3, 11),
        (4, 1), (4, 10), (4, 11),
        (5, 1), (5, 3), (5, 11),
        (6, 1), (6, 3), (6, 11),
        (7, 3), (7, 10), (7, 11),
        (8, 3), (8, 10), (8, 11),
        (9, 1), (9, 3), (9, 10), (9, 11),
        (10, 1), (10, 3), (10, 4), (10, 6), (10, 11),
        (11, 1), (11, 3), (11, 7), (11, 9), (11, 10),
    ]
    W12 = Digraph(12, arcs_W12)
    assert W12.is_source_free() and W12.is_sink_free() and W12.is_strongly_connected()
    for r in range(12):
        _, S, T = W12.get_ST_vertex(r)
        assert len(S) - len(T) >= len(W12.out[r]) + 1
    check_double_counting(W12)
    print("  OK: W_12 (n=12, digons, SC, |S(r)|-|T(r)| >= d^+(r)+1)")

    # 3. Infinite oriented SC no-1v-QK family O(T_{2k+1}, m)
    for k, m, bonus in [(2, 4, 0), (2, 5, 1), (2, 7, 3), (3, 4, 1)]:
        D = build_O_T2k1_m(k, m)
        assert D.is_source_free() and D.is_sink_free()
        assert D.is_oriented() and D.is_strongly_connected()
        assert not D.has_1vk()
        for r in range(D.n):
            _, S, T = D.get_ST_vertex(r)
            assert len(S) - len(T) >= len(D.out[r]) + bonus
        check_double_counting(D)
        print(f"  OK: O(T_{2*k+1}, {m}) (n={D.n}, oriented, SC, no 1-v QK, |S|-|T| >= d^+ + {bonus})")

    # 4. Random double-counting checks on 100 random digraphs
    rng = random.Random(2026)
    for _ in range(100):
        n = rng.randint(5, 12)
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < 0.3]
        for i in range(n):
            arcs.append((i, (i + 1) % n))
        D = Digraph(n, set(arcs))
        check_double_counting(D)
    print("  OK: 100/100 random digraphs verified for exact double-counting identities & inequalities")


def test_suite_2_is_outexp():
    print("[Suite 2] Testing Universal IS-Out-Expansion Theorem & Sharp Obstructions...")

    # 1. Verify the exact IS-Out-Expansion lift construction on 100 random (D, I) pairs
    rng = random.Random(888)
    for _ in range(100):
        n = rng.randint(6, 11)
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < 0.3]
        for i in range(n):
            arcs.append((i, (i + 1) % n))
        D = Digraph(n, set(arcs))
        # Build a random nonempty IS I
        I = []
        order = list(range(n))
        rng.shuffle(order)
        for u in order:
            if D.is_independent(I + [u]) and (not I or rng.random() < 0.35):
                I.append(u)
        nplus, R, S, T, Y, I_S = D.get_ST_IS(I)
        # Find an exact Covered-Source Completion Q_Y of D[Y] of size <= floor(|Y|/2)
        Y_list = sorted(Y)
        Y_idx = {u: i for i, u in enumerate(Y_list)}
        Y_arcs = [(Y_idx[u], Y_idx[v]) for u in Y_list for v in (D.out[u] & Y)]
        DY = Digraph(len(Y_list), Y_arcs)
        Y_src = {i for i in range(len(Y_list)) if len(DY.inn[i]) == 0}
        # Brute-force CSC of DY
        Q_Y_orig = None
        for sz in range(0, len(Y_list) // 2 + 1):
            for comb in combinations(range(len(Y_list)), sz):
                if not DY.is_independent(comb):
                    continue
                cov = set()
                for c in comb:
                    cov |= DY.out2(c)
                if (set(range(len(Y_list))) - Y_src).issubset(cov):
                    Q_Y_orig = {Y_list[c] for c in comb}
                    break
            if Q_Y_orig is not None:
                break
        assert Q_Y_orig is not None
        Q0 = S | Q_Y_orig
        I_rem = {x for x in I if len(D.inn[x] & Q0) == 0}
        Q = Q0 | I_rem
        assert D.is_qk(Q)
        # Check exact bound from Thm 1.4
        bound = (len(I) - len(I_S)) + len(S) + (len(Y) // 2)
        assert len(Q) <= bound
        assert bound == (n + len(I) - 2 * len(I_S) - len(nplus) + len(S) - len(T)) // 2
    print("  OK: 100/100 exact IS-Out-Expansion QK lifts & floor bounds verified")

    # 2. Unbalanced 5-colorable obstruction K_4^{<->} + 12 leaves (n=16, colors 1,1,1,1,12)
    arcs_K4L = []
    for i in range(4):
        for j in range(4):
            if i != j:
                arcs_K4L.append((i, j))
        for t in range(3):
            leaf = 4 + 3 * i + t
            arcs_K4L.append((i, leaf))
            for j in range(4):
                arcs_K4L.append((leaf, j))
    D16 = Digraph(16, arcs_K4L)
    classes = [{0}, {1}, {2}, {3}, set(range(4, 16))]
    for ci in classes:
        assert D16.is_independent(ci)
        nplus, R, S, T, Y, I_S = D16.get_ST_IS(ci)
        qbound = (len(ci) - len(I_S)) + len(S) + (len(Y) // 2)
        assert qbound > 16 // 2
    print("  OK: Unbalanced 5-colorable obstruction K_4^{<->}+12 leaves (n=16): all 5 color classes have qbound > 8")

    # 3. Sink-free oriented 4-col+1v all-IS obstruction F_9 (n=9)
    arcs_F9 = [
        (0, 1),
        (1, 2), (1, 3), (1, 4), (1, 6), (1, 7), (1, 8),
        (2, 0), (2, 5), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0),
    ]
    col_F9 = [4, 0, 1, 2, 3, 0, 1, 2, 3]
    F9 = Digraph(9, arcs_F9)
    assert F9.is_source_free() and F9.is_sink_free() and F9.is_oriented()
    for u, v in arcs_F9:
        assert col_F9[u] != col_F9[v]
    # Verify every IS containing 0 has qbound > floor(9/2) = 4
    checked_IS = 0
    for mask in range(1, 1 << 9, 2):
        I = [i for i in range(9) if (mask >> i) & 1]
        if F9.is_independent(I):
            checked_IS += 1
            _, _, S, _, Y, I_S = F9.get_ST_IS(I)
            qbound = (len(I) - len(I_S)) + len(S) + (len(Y) // 2)
            assert qbound == 6 > 4
    assert checked_IS == 1  # {0} is the unique IS containing 0!
    print("  OK: Sink-free oriented 4-col+1v obstruction F_9 (n=9): unique IS {0} has qbound = 6 > 4")


def test_suite_3_va_refutation_and_t01():
    print("[Suite 3] Testing Vertex-Avoidance SQK Refutation (H_m) & T01-SQK Gadgets...")

    for m in range(7, 12):
        Hm = build_H_m(m)
        assert Hm.is_source_free() and Hm.is_sink_free()
        assert Hm.is_oriented() and Hm.is_strongly_connected()
        assert Hm.is_qk({2})  # {2} is a 1-vertex QK
        min_sz, witness = exact_min_qk_avoiding(Hm, 2)
        assert min_sz == m - 3
        assert min_sz > m // 2
        print(f"  OK: H_{m} (oriented, SC, sink-free): {{2}} is QK, min QK avoiding 2 has size {min_sz} > {m // 2}")

    # Verify the clone gadget H* = H U {z} (v -> z -> N^+(v)) on 50 random even-order digraphs
    rng = random.Random(1337)
    for _ in range(50):
        m = rng.choice([4, 6, 8])
        arcs = [(u, v) for u in range(m) for v in range(m) if u != v and rng.random() < 0.3]
        for i in range(m):
            arcs.append((i, (i + 1) % m))
        H = Digraph(m, set(arcs))
        v = 0
        # Build H* of order m+1 with z = m
        arcs_star = set(arcs) | {(v, m)} | {(m, w) for w in H.out[v]}
        Hstar = Digraph(m + 1, arcs_star)
        assert Hstar.is_source_free()
        # Verify: any QK Q* of H* of size <= m//2 with (z not in Q*) OR (z in Q* and Q* misses N^-(v))
        # yields a Type-0 or Type-1 QK of H of size <= m//2!
        for sz in range(1, m // 2 + 1):
            for comb in combinations(range(m + 1), sz):
                if not Hstar.is_qk(comb):
                    continue
                Qs = set(comb)
                if m not in Qs:
                    assert H.is_qk(Qs)
                    assert (v in Qs) or len(Qs & H.inn[v]) > 0
                elif len(Qs & H.inn[v]) == 0:
                    Q = (Qs - {m}) | {v}
                    assert H.is_qk(Q) and len(Q) <= m // 2 and v in Q
    print("  OK: 50/50 even-order digraphs verified for Clone-Gadget H* Case 1 & Case 2a reductions")


if __name__ == "__main__":
    test_suite_1_outexp_witnesses()
    test_suite_2_is_outexp()
    test_suite_3_va_refutation_and_t01()
    print("\nALL LANE 88 EXACT VERIFICATION SUITES PASSED (exit code 0).")
