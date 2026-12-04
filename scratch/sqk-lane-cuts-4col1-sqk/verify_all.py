#!/usr/bin/env python3
"""
Exact integer / Fraction verifier for:
  Target 1: Minimum-Order SQK Counterexample Cut, Connectivity, Bridge, SCC, & Out-Expansion Exclusions
  Target 2: Direct 2-KP + 1v (4-Colorable + 1v) & 5-Colorable SQK / Full FSQK (<= 1/2)
All checks use exact integer or fractions.Fraction arithmetic (zero floating-point).
"""

from fractions import Fraction
import random


class Digraph:
    def __init__(self, n, arcs=()):
        self.n = n
        self.out = [set() for _ in range(n)]
        self.inn = [set() for _ in range(n)]
        for u, v in arcs:
            if u != v:
                self.out[u].add(v)
                self.inn[v].add(u)

    def add_arc(self, u, v):
        if u != v:
            self.out[u].add(v)
            self.inn[v].add(u)

    def induced(self, subset):
        verts = sorted(subset)
        idx = {v: i for i, v in enumerate(verts)}
        arcs = []
        for u in verts:
            for v in self.out[u]:
                if v in idx:
                    arcs.append((idx[u], idx[v]))
        return Digraph(len(verts), arcs), verts

    def sources(self, subset=None):
        S = set(range(self.n)) if subset is None else set(subset)
        return {v for v in S if not (self.inn[v] & S)}

    def is_source_free(self, subset=None):
        return len(self.sources(subset)) == 0

    def is_independent(self, Q):
        Q = set(Q)
        for u in Q:
            if self.out[u] & Q:
                return False
        return True

    def dom1(self, Q, subset=None):
        S = set(range(self.n)) if subset is None else set(subset)
        d1 = set(Q) & S
        for u in Q:
            d1 |= (self.out[u] & S)
        return d1

    def dom2(self, Q, subset=None):
        S = set(range(self.n)) if subset is None else set(subset)
        d1 = self.dom1(Q, S)
        d2 = set(d1)
        for u in d1:
            d2 |= (self.out[u] & S)
        return d2

    def is_qk(self, Q, subset=None):
        S = set(range(self.n)) if subset is None else set(subset)
        Q = set(Q)
        return Q.issubset(S) and self.is_independent(Q) and self.dom2(Q, S) == S

    def all_qks(self, subset=None):
        S = sorted(range(self.n) if subset is None else subset)
        Sset = set(S)
        adj = {u: (self.out[u] | self.inn[u]) & Sset for u in S}
        res = []

        def dfs(i, cur, avail):
            if self.dom2(cur, Sset) == Sset:
                res.append(frozenset(cur))
            for j in range(i, len(S)):
                v = S[j]
                if v in avail:
                    dfs(j + 1, cur | {v}, avail - adj[v] - {v})

        dfs(0, set(), set(S))
        return res

    def min_size_qk(self, subset=None):
        qks = self.all_qks(subset)
        assert qks, "Chvatal-Lovasz guarantees at least one QK"
        return min(qks, key=len)

    def min_weight_qk(self, w, subset=None):
        qks = self.all_qks(subset)
        assert qks
        return min(qks, key=lambda q: sum(w[v] for v in q))


# ---------------------------------------------------------------------------
# Constructive algorithms from our proofs
# ---------------------------------------------------------------------------

def covered_source_completion(D, subset):
    """Theorem 1.1: Constructive Covered-Source Completion (exact)."""
    S = set(subset)
    if not S:
        return set()
    srcs = D.sources(S)
    if not srcs:
        Q = set(D.min_size_qk(S))
        assert 2 * len(Q) <= len(S)
        return Q
    s = min(srcs)
    out_s = D.out[s] & S
    if not out_s:
        return covered_source_completion(D, S - {s})
    rem = S - {s} - out_s
    Qp = covered_source_completion(D, rem)
    return {s} | Qp


def weighted_covered_source_completion(D, subset, w):
    """Theorem 2.4: Constructive Weighted Covered-Source Completion (exact Fraction)."""
    S = set(subset)
    if not S:
        return set()
    srcs = D.sources(S)
    if not srcs:
        Q = set(D.min_weight_qk(w, S))
        assert sum(w[v] for v in Q) <= Fraction(1, 2) * sum(w[v] for v in S)
        return Q
    s = min(srcs)
    out_s = D.out[s] & S
    if w[s] <= sum(w[v] for v in out_s):
        rem = S - {s} - out_s
        Qp = weighted_covered_source_completion(D, rem, w)
        return {s} | Qp
    else:
        S_no_s = S - {s}
        T = D.sources(S_no_s) - srcs
        nT = set(T)
        for t in T:
            nT |= (D.out[t] & S_no_s)
        rem = S_no_s - nT
        Qpp = weighted_covered_source_completion(D, rem, w)
        return T | Qpp


def construct_bridge_qk(D, X, Y, u, v):
    """
    Theorem 1.6: Constructive QK of size <= n//2 across any non-pendant bridge (u->v or u<->v)
    between X (containing u) and Y (containing v), |Y| >= 2, |X| >= 2.
    """
    X = set(X)
    Y = set(Y)
    n = len(X) + len(Y)
    # Ensure D[X] and D[Y] source status
    x_sf = D.is_source_free(X)
    y_sf = D.is_source_free(Y)
    if x_sf and y_sf:
        QX = set(D.min_size_qk(X))
        QY = set(D.min_size_qk(Y))
        if not (u in QX and v in QY):
            Q = QX | QY
        else:
            QYp = covered_source_completion(D, Y - {v})
            Q = QX | QYp
        assert D.is_qk(Q) and 2 * len(Q) <= n
        return Q
    if x_sf and not y_sf:
        # v is unique source of D[Y] and |Y| >= 2 => d^+_{D[Y]}(v) >= 1
        QX = set(D.min_size_qk(X))
        if u in QX:
            QYp = covered_source_completion(D, Y - {v})
            Q = QX | QYp
        else:
            QY = {v} | covered_source_completion(D, Y - {v} - (D.out[v] & Y))
            Q = QX | QY
        assert D.is_qk(Q) and 2 * len(Q) <= n
        return Q
    if y_sf and not x_sf:
        return construct_bridge_qk(D, Y, X, v, u)
    # Both u source of D[X] and v source of D[Y] (digon bridge u<->v)
    QXp = covered_source_completion(D, X - {u} - (D.out[u] & X))
    QYp = covered_source_completion(D, Y - {v})
    Q = {u} | QXp | QYp
    assert D.is_qk(Q) and 2 * len(Q) <= n
    return Q


def construct_thm23_qk(D, r):
    """Theorem 2.3: Constructive QK of size <= n//2 when sharp out-expansion criterion holds."""
    V = set(range(D.n))
    out_r = D.out[r]
    d = len(out_r)
    if d == 0:
        # Sink reduction: D - r is source-free
        Q = set(D.min_size_qk(V - {r}))
        if not D.is_qk(Q):
            Q = Q | {r}
        return Q
    Yp = V - {r} - out_r
    S = D.sources(Yp)
    nS_Yp = set()
    for s in S:
        nS_Yp |= (D.out[s] & Yp)
    Ypp = Yp - S - nS_Yp
    Qpp = covered_source_completion(D, Ypp)
    if (S | Qpp) & D.inn[r]:
        Q = S | Qpp
    elif not nS_Yp:
        Q = {r} | Qpp
    else:
        Q = {r} | S | Qpp
    assert D.is_qk(Q) and 2 * len(Q) <= D.n
    return Q


# ---------------------------------------------------------------------------
# Verification Suites
# ---------------------------------------------------------------------------

def suite1_covered_source_and_directed_cuts():
    print("=== SUITE 1: Theorems 1.1, 1.2, 2.4 (Unweighted & Weighted CSC + Directed Cuts) ===")
    rng = random.Random(101)
    # 1a. Unweighted CSC (Thm 1.1) & Weighted CSC (Thm 2.4) on 4-col (2-KP) digraphs with sources & digons
    csc_ok = 0
    wcsc_ok = 0
    for trial in range(120):
        n = rng.randint(3, 10)
        col = [rng.randint(0, 3) for _ in range(n)]
        D = Digraph(n)
        p = rng.choice([0.15, 0.35, 0.55])
        for i in range(n):
            for j in range(n):
                if col[i] != col[j] and rng.random() < p:
                    D.add_arc(i, j)
        V = set(range(n))
        srcs = D.sources(V)
        # Thm 1.1
        Q = covered_source_completion(D, V)
        assert D.is_independent(Q) and (V - srcs).issubset(D.dom2(Q, V)) and 2 * len(Q) <= n
        csc_ok += 1
        # Thm 2.4 with exact Fraction weights
        raw = [rng.choice([0, 0, 1, 2, 5, 11]) for _ in range(n)]
        tot = sum(raw) or 1
        w = [Fraction(x, tot) for x in raw]
        Qw = weighted_covered_source_completion(D, V, w)
        assert D.is_independent(Qw) and (V - srcs).issubset(D.dom2(Qw, V))
        assert sum(w[v] for v in Qw) <= Fraction(1, 2) * sum(w)
        wcsc_ok += 1
    print(f"  [PASS] Theorem 1.1 (Covered-Source Completion): {csc_ok}/{csc_ok} exact checks")
    print(f"  [PASS] Theorem 2.4 (Weighted CSC, exact Fraction): {wcsc_ok}/{wcsc_ok} exact checks")

    # 1b. Theorem 1.2 (Source-Free Directed-Cut Exclusion for BOTH Integral SQK & Full FSQK <= 1/2)
    dc_ok = 0
    for trial in range(80):
        nx = rng.randint(2, 5)
        ny = rng.randint(2, 5)
        n = nx + ny
        D = Digraph(n)
        # Source-free X and source-free Y
        for i in range(nx):
            D.add_arc(i, (i + 1) % nx)
        for i in range(ny):
            D.add_arc(nx + i, nx + ((i + 1) % ny))
        for i in range(nx):
            for j in range(nx):
                if i != j and rng.random() < 0.3:
                    D.add_arc(i, j)
        for i in range(ny):
            for j in range(ny):
                if i != j and rng.random() < 0.3:
                    D.add_arc(nx + i, nx + j)
        # Arbitrary arcs X -> Y, zero arcs Y -> X
        for i in range(nx):
            for j in range(ny):
                if rng.random() < 0.4:
                    D.add_arc(i, nx + j)
        X = set(range(nx))
        Y = set(range(nx, n))
        raw = [rng.randint(0, 7) for _ in range(n)]
        tot = sum(raw) or 1
        w = [Fraction(x, tot) for x in raw]
        # Integral construction
        QX = set(D.min_size_qk(X))
        RY = Y - D.dom1(QX, set(range(n)))
        QR = covered_source_completion(D, RY)
        Q = QX | QR
        assert D.is_qk(Q) and 2 * len(Q) <= n
        # Weighted FSQK construction
        QXw = set(D.min_weight_qk(w, X))
        RYw = Y - D.dom1(QXw, set(range(n)))
        QRw = weighted_covered_source_completion(D, RYw, w)
        Qw = QXw | QRw
        assert D.is_qk(Qw) and sum(w[v] for v in Qw) <= Fraction(1, 2) * sum(w)
        dc_ok += 1
    print(f"  [PASS] Theorem 1.2 (Source-Free Directed-Cut Exclusion, Int + FSQK): {dc_ok}/{dc_ok} exact checks")


def suite2_bridges_and_1cuts():
    print("\n=== SUITE 2: Theorems 1.5 & 1.6 (Complete Bridge Exclusion & 1-Vertex Cut Exclusions) ===")
    rng = random.Random(202)
    bridge_ok = 0
    for trial in range(120):
        nx = rng.randint(2, 5)
        ny = rng.randint(2, 5)
        n = nx + ny
        D = Digraph(n)
        u = 0
        v = nx
        mode = trial % 3  # 0: directed bridge u->v (v source of Y); 1: digon bridge (both sf); 2: digon bridge (both sources)
        # Build X
        if mode != 2:
            for i in range(nx):
                D.add_arc(i, (i + 1) % nx)
        else:
            # u is source of D[X], d^+_{D[X]}(u) >= 1
            D.add_arc(0, 1)
            for i in range(1, nx):
                D.add_arc(i, 1 + (i % (nx - 1)))
        # Build Y
        if mode == 1:
            for i in range(ny):
                D.add_arc(nx + i, nx + ((i + 1) % ny))
        else:
            # v is source of D[Y], d^+_{D[Y]}(v) >= 1
            D.add_arc(nx, nx + 1)
            for i in range(1, ny):
                D.add_arc(nx + i, nx + 1 + (i % (ny - 1)))
        # Add bridge
        D.add_arc(u, v)
        if mode in (1, 2):
            D.add_arc(v, u)
        assert D.is_source_free()
        Q = construct_bridge_qk(D, set(range(nx)), set(range(nx, n)), u, v)
        assert D.is_qk(Q) and 2 * len(Q) <= n
        bridge_ok += 1
    print(f"  [PASS] Theorem 1.5 (Complete Bridge Exclusion, directed & digon): {bridge_ok}/{bridge_ok} exact checks")

    # Theorem 1.6(a)-(b): 1-vertex cut with B^+ = empty, A^+ = empty, or |B| in {1, 2} with B^-, B^+ != empty
    cut_ok = 0
    for trial in range(90):
        na = rng.randint(2, 5)
        case = trial % 3
        if case == 0:
            # B^+ = empty, B^- != empty
            nb = rng.randint(2, 4)
            n = na + nb + 1
            D = Digraph(n)
            v = 0
            A = set(range(1, na + 1))
            B = set(range(na + 1, n))
            # Source-free A U {v}
            for i in range(na + 1):
                D.add_arc(i, (i + 1) % (na + 1))
            # Source-free B with arc into v, zero arcs from v
            for i in range(nb):
                D.add_arc(na + 1 + i, na + 1 + ((i + 1) % nb))
            D.add_arc(na + 1, v)
            assert D.is_source_free()
            QA = set(D.min_size_qk(A | {v}))
            QB = set(D.min_size_qk(B))
            if v not in QA:
                Q = QA | QB
            elif QB & D.inn[v]:
                Q = covered_source_completion(D, A) | QB
            else:
                Q = QA | QB
            assert D.is_qk(Q) and 2 * len(Q) <= n
            cut_ok += 1
        elif case == 1:
            # A^+ = empty, B^- = empty, B^+ != empty
            nb = rng.randint(1, 4)
            n = na + nb + 1
            D = Digraph(n)
            v = 0
            A = set(range(1, na + 1))
            B = set(range(na + 1, n))
            for i in range(na):
                D.add_arc(1 + i, 1 + ((i + 1) % na))
            D.add_arc(1, v)
            D.add_arc(v, na + 1)
            for i in range(1, nb):
                D.add_arc(na + i, na + 1 + i)
            assert D.is_source_free()
            QA = set(D.min_size_qk(A))
            if QA & D.inn[v]:
                Q = QA | covered_source_completion(D, B)
            else:
                Q = QA | {v} | covered_source_completion(D, B - (D.out[v] & B))
            assert D.is_qk(Q) and 2 * len(Q) <= n
            cut_ok += 1
        else:
            # |B| = 2, B^-, B^+ != empty (Theorem 1.6(b))
            nb = 2
            n = na + nb + 1
            D = Digraph(n)
            v = 0
            A = set(range(1, na + 1))
            b1, b2 = na + 1, na + 2
            for i in range(na + 1):
                D.add_arc(i, (i + 1) % (na + 1))
            D.add_arc(b1, v)
            if rng.random() < 0.5:
                D.add_arc(v, b2)
                D.add_arc(b2, b1)
            else:
                D.add_arc(v, b1)
                D.add_arc(b1, b2)
            assert D.is_source_free()
            # {b1} is ALWAYS a Type-1 QK of D[B U {v}]!
            Q = {b1} | covered_source_completion(D, A)
            assert D.is_qk(Q) and 2 * len(Q) <= n
            cut_ok += 1
    print(f"  [PASS] Theorem 1.6 (1-Vertex Cut Exclusions: B+=0, A+=0, |B|=2): {cut_ok}/{cut_ok} exact checks")


def suite3_target2_theorems_and_obstruction():
    print("\n=== SUITE 3: Target 2 (Theorems 2.1, 2.2, 2.3 & Sharp n=4 Obstruction) ===")
    rng = random.Random(303)

    # 3a. Theorem 2.3 constructive verification on 4-col + 1v digraphs
    t23_ok = 0
    for trial in range(150):
        n = rng.randint(6, 11)
        col = [-1] + [(i - 1) % 4 for i in range(1, n)]
        D = Digraph(n)
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                if i > 0 and j > 0 and col[i] == col[j]:
                    continue
                if rng.random() < 0.45:
                    D.add_arc(i, j)
        if not D.is_source_free():
            continue
        Yp = set(range(n)) - {0} - D.out[0]
        S = D.sources(Yp)
        nS_Yp = set()
        for s in S:
            nS_Yp |= (D.out[s] & Yp)
        d = len(D.out[0])
        cond = (d == 0) or (not nS_Yp and len(S) <= d + 1) or (nS_Yp and len(S) - len(nS_Yp) <= d - 1)
        if cond:
            Q = construct_thm23_qk(D, 0)
            assert D.is_qk(Q) and 2 * len(Q) <= n
            t23_ok += 1
    print(f"  [PASS] Theorem 2.3 (2-KP+1v Out-Expansion Integral SQK): {t23_ok} constructive checks passed")

    # 3b. Theorem 2.2 constructive verification (5-colorable Color-Complement Full FSQK <= 1/2)
    t22_ok = 0
    for trial in range(400):
        n = 10
        col = [i % 5 for i in range(n)]
        D = Digraph(n)
        for i in range(n):
            for j in range(n):
                if col[i] != col[j] and rng.random() < 0.72:
                    D.add_arc(i, j)
        if not D.is_source_free():
            continue
        C = [{i for i in range(n) if col[i] == c} for c in range(5)]
        if not all(D.is_source_free(set(range(n)) - C[c] - D.dom1(C[c])) for c in range(5)):
            continue
        # Test 5 random exact Fraction weight distributions per qualifying graph
        for _ in range(5):
            raw = [rng.randint(0, 10) for _ in range(n)]
            tot = sum(raw) or 1
            w = [Fraction(x, tot) for x in raw]
            # Theorem 2.2 averaging guarantees some color class c with w(N^+(C[c])) >= w(C[c])
            chosen = None
            for c in range(5):
                out_c = D.dom1(C[c]) - C[c]
                if sum(w[v] for v in out_c) >= sum(w[v] for v in C[c]):
                    chosen = c
                    break
            assert chosen is not None
            Yp = set(range(n)) - D.dom1(C[chosen])
            QYp = set(D.min_weight_qk(w, Yp))
            Q = (C[chosen] - D.dom1(QYp)) | QYp
            assert D.is_qk(Q)
            assert sum(w[v] for v in Q) <= Fraction(1, 2) * sum(w)
            t22_ok += 1
    assert t22_ok >= 50, f"Expected >=50 Theorem 2.2 checks, got {t22_ok}"
    print(f"  [PASS] Theorem 2.2 (5-Colorable Color-Complement Full FSQK <= 1/2, exact Fraction): {t22_ok} checks passed")

    # 3c. Sharp n=4 obstruction refuting naive Prescribed-1-Cover IS-FSQK on 2-KP
    H4 = Digraph(4, [(0, 3), (1, 0), (2, 1), (3, 1), (3, 2)])
    assert H4.is_source_free()
    # Verify 3-colorable (hence 2-KP): {0, 2}, {1}, {3}
    col4 = [0, 1, 0, 2]
    for u in range(4):
        for v in H4.out[u]:
            assert col4[u] != col4[v]
    qks4 = H4.all_qks()
    qks_1cov_0 = [q for q in qks4 if (0 in q) or (q & H4.inn[0])]
    assert set(qks_1cov_0) == {frozenset({0}), frozenset({0, 2})}, f"Unexpected QKs 1-covering 0: {qks_1cov_0}"
    assert all(0 in q for q in qks_1cov_0)
    w4 = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    min_w = min(sum(w4[v] for v in q) for q in qks_1cov_0)
    assert min_w == Fraction(1) > Fraction(1, 2)
    print(f"  [PASS] Sharp n=4 Obstruction H4 (3-col/2-KP): QKs 1-covering u=0 are {{0}} and {{0,2}}, min w(Q) = {min_w} > 1/2")


if __name__ == "__main__":
    suite1_covered_source_and_directed_cuts()
    suite2_bridges_and_1cuts()
    suite3_target2_theorems_and_obstruction()
    print("\nALL 3 SUITES PASSED (EXACT INTEGER / FRACTION VERIFICATION).")
