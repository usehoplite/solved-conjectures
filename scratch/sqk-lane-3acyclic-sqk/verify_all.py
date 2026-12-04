#!/usr/bin/env python3
"""Exact integer/Fraction verification for Lane 102: 3-Acyclic Digraphs SQK/FSQK/WLQK."""

from fractions import Fraction
from itertools import permutations
import sys


class Digraph:
    def __init__(self, n, arcs):
        self.n = n
        self.arcs = set((u, v) for (u, v) in arcs if u != v)
        self.out = [set() for _ in range(n)]
        self.inn = [set() for _ in range(n)]
        for u, v in self.arcs:
            self.out[u].add(v)
            self.inn[v].add(u)

    def is_oriented(self):
        return all((v, u) not in self.arcs for (u, v) in self.arcs)

    def is_source_free(self):
        return all(len(self.inn[v]) >= 1 for v in range(self.n))

    def is_strongly_connected(self):
        for s in range(self.n):
            vis = {s}
            stack = [s]
            while stack:
                u = stack.pop()
                for v in self.out[u]:
                    if v not in vis:
                        vis.add(v)
                        stack.append(v)
            if len(vis) != self.n:
                return False
        return True

    def nplus(self, S):
        res = set()
        for u in S:
            res |= self.out[u]
        return res

    def nplus_closed(self, S):
        return set(S) | self.nplus(S)

    def is_indep(self, S):
        S = set(S)
        return len(self.nplus(S) & S) == 0

    def is_qk(self, Q, Vsub=None):
        Vsub = set(range(self.n)) if Vsub is None else set(Vsub)
        Q = set(Q)
        if not Q.issubset(Vsub):
            return False
        if not self.is_indep(Q):
            return False
        r1 = Q | (self.nplus(Q) & Vsub)
        r2 = r1 | (self.nplus(r1) & Vsub)
        return r2 == Vsub

    def is_acyclic(self, S):
        rem = set(S)
        while rem:
            srcs = {u for u in rem if len(self.inn[u] & rem) == 0}
            if not srcs:
                return False
            rem -= srcs
        return True

    def dag_out_kernel(self, S):
        K = set()
        rem = set(S)
        while rem:
            srcs = {u for u in rem if len(self.inn[u] & rem) == 0}
            assert srcs, "Induced subdigraph is not acyclic"
            K |= srcs
            rem -= (srcs | (self.nplus(srcs) & rem))
        assert self.is_indep(K)
        assert set(S).issubset(self.nplus_closed(K))
        return K

    def all_qks(self, Vsub=None):
        Vsub = list(range(self.n)) if Vsub is None else sorted(Vsub)
        Vset = set(Vsub)
        m = len(Vsub)
        adj = [((self.out[v] | self.inn[v]) & Vset) for v in Vsub]
        res = []

        def dfs(idx, cur, avail):
            if idx == m:
                r1 = cur | (self.nplus(cur) & Vset)
                r2 = r1 | (self.nplus(r1) & Vset)
                if r2 == Vset:
                    res.append(frozenset(cur))
                return
            ub = cur | avail
            r1 = ub | (self.nplus(ub) & Vset)
            r2 = r1 | (self.nplus(r1) & Vset)
            if r2 != Vset:
                return
            v = Vsub[idx]
            if v in avail:
                dfs(idx + 1, cur | {v}, avail - {v} - adj[idx])
            dfs(idx + 1, cur, avail - {v})

        dfs(0, set(), set(Vset))
        return res


def stage3_qk(D, A1, A2, A3):
    K1 = D.dag_out_kernel(A1)
    K2 = D.dag_out_kernel(set(A2) - D.nplus(K1))
    K3 = D.dag_out_kernel(set(A3) - D.nplus(K1 | K2))
    Q3 = K3
    Q2 = K2 - D.nplus(Q3)
    Q1 = K1 - D.nplus(Q2 | Q3)
    Q = Q1 | Q2 | Q3
    assert D.is_qk(Q)
    assert (K1 | K2 | K3).issubset(D.nplus_closed(Q))
    return frozenset(Q)


def cascade_shift(D, A1, A2, A3):
    A1, A2, A3 = set(A1), set(A2), set(A3)
    t1 = A1 | (A2 - D.nplus(A1))
    t2 = A2 & D.nplus(A1)
    h1 = t1 | (A3 - D.nplus(t1))
    t3 = A3 & D.nplus(t1)
    h2 = t2 | (t3 - D.nplus(t2))
    h3 = t3 & D.nplus(t2)
    assert D.is_acyclic(h1) and D.is_acyclic(h2) and D.is_acyclic(h3)
    assert h1 | h2 | h3 == A1 | A2 | A3
    assert len(h1) + len(h2) + len(h3) == len(A1) + len(A2) + len(A3)
    return h1, h2, h3


def get_6perm_qks(D, A, do_shift=False):
    F = set()
    for p in permutations((0, 1, 2)):
        B = (A[p[0]], A[p[1]], A[p[2]])
        if do_shift:
            B = cascade_shift(D, *B)
        F.add(stage3_qk(D, *B))
    return sorted(F, key=lambda s: (len(s), sorted(s)))


def full_lift_family(D, A, do_shift=False):
    F = set()
    V = set(range(D.n))
    for p in permutations((0, 1, 2)):
        B = (A[p[0]], A[p[1]], A[p[2]])
        if do_shift:
            B = cascade_shift(D, *B)
        K = D.dag_out_kernel(B[0])
        R = V - D.nplus_closed(K)
        for qr in D.all_qks(R):
            Q = (K - D.nplus(qr)) | qr
            assert D.is_qk(Q)
            F.add(frozenset(Q))
    return sorted(F, key=lambda s: (len(s), sorted(s)))


def verify_fsqk_primal(n, F, probs, target):
    assert sum(probs) == Fraction(1)
    assert all(p >= 0 for p in probs)
    for v in range(n):
        val = sum(p for Q, p in zip(F, probs) if v in Q)
        assert val <= target, f"FSQK primal failed at v={v}: {val} > {target}"


def verify_wlqk_primal(D, F, probs, target):
    assert sum(probs) == Fraction(1)
    assert all(p >= 0 for p in probs)
    for v in range(D.n):
        val = sum(p for Q, p in zip(F, probs) if v in D.nplus_closed(Q))
        assert val >= target, f"WLQK primal failed at v={v}: {val} < {target}"


def build_C6_blowup(sizes):
    """Blown-up C_6: K_0 -> b_0 -> K_1 -> b_1 -> K_2 -> b_2 -> K_0."""
    s0, s1, s2 = sizes
    n = s0 + s1 + s2 + 3
    K = [
        set(range(0, s0)),
        set(range(s0, s0 + s1)),
        set(range(s0 + s1, s0 + s1 + s2)),
    ]
    b = [s0 + s1 + s2 + k for k in range(3)]
    arcs = []
    for k in range(3):
        kp = (k + 1) % 3
        for u in K[k]:
            arcs.append((u, b[k]))
        for v in K[kp]:
            arcs.append((b[k], v))
    D = Digraph(n, arcs)
    A = [K[k] | {b[k]} for k in range(3)]
    return D, A, K, b


def build_G_shift(t):
    n = 3 * t + 9
    K = [set(range(k * t, (k + 1) * t)) for k in range(3)]
    b = [3 * t + k for k in range(3)]
    c = [3 * t + 3 + k for k in range(3)]
    d = [3 * t + 6 + k for k in range(3)]
    arcs = []
    for k in range(3):
        kp = (k + 1) % 3
        km = (k + 2) % 3
        for u in K[k]:
            arcs.extend([(u, b[k]), (u, c[k]), (u, d[k])])
        for v in K[kp]:
            arcs.append((b[k], v))
        arcs.extend([(b[k], b[kp]), (b[k], c[kp])])
        arcs.extend([(c[k], d[kp]), (c[k], c[km])])
        for v in K[km]:
            arcs.append((d[k], v))
        arcs.extend([(d[k], b[km]), (d[k], d[km])])
    D = Digraph(n, arcs)
    A = [K[k] | {b[k], c[k], d[k]} for k in range(3)]
    return D, A, K


def main():
    # 1. Verify C_6^(t) family (n=7 minimal & t=2,3,4): refutes 6perm_raw -> 1 & raw out-kernel averaging -> +inf
    for label, sizes in [("minimal n=7", (2, 1, 1)), ("t=2 (n=9)", (2, 2, 2)), ("t=3 (n=12)", (3, 3, 3)), ("t=4 (n=15)", (4, 4, 4))]:
        D, A, K, b = build_C6_blowup(sizes)
        assert D.is_oriented() and D.is_strongly_connected()
        assert all(D.is_acyclic(Ak) for Ak in A)
        K_all = frozenset(K[0] | K[1] | K[2])
        F6 = get_6perm_qks(D, A, do_shift=False)
        assert F6 == [K_all], f"Expected single QK K_all on C6 {label}"
        assert len(K_all) > D.n // 2
        if sizes == (2, 2, 2):
            assert all(len(D.dag_out_kernel(Ak)) - len(D.nplus(D.dag_out_kernel(Ak))) == 1 for Ak in A)
    print("[PASS] 1. C_6^(t) family (oriented SC bipartite 3-acyclic): 6perm_raw collapses to K1|K2|K3, ratio 3t/(3t+3) -> 1, FSQK=1, |Kk|-|N+(Kk)|=t-1 -> +inf (min n=7: 4 > 3)")

    # 2. Verify G_shift^(t) (t=4,5,6; n=21,24,27): refutes 6perm_sh -> 1 & Cascade-Shifted Out-Kernel Averaging -> +inf
    for t in (4, 5, 6):
        D, A, K = build_G_shift(t)
        assert D.is_oriented() and D.is_strongly_connected()
        assert all(D.is_acyclic(Ak) for Ak in A)
        K_all = frozenset(K[0] | K[1] | K[2])
        for p in permutations((0, 1, 2)):
            h1, h2, h3 = cascade_shift(D, A[p[0]], A[p[1]], A[p[2]])
            assert (h1, h2, h3) == (A[p[0]], A[p[1]], A[p[2]]), "Cascade shift must be identity"
            K1 = D.dag_out_kernel(h1)
            assert len(K1) - len(D.nplus(K1)) == t - 3 > 0
        F6s = get_6perm_qks(D, A, do_shift=True)
        assert F6s == [K_all]
        assert len(K_all) == 3 * t > D.n // 2
    print("[PASS] 2. G_shift^(t) family (oriented SC 3-acyclic, t=4..6, n=21..27): Cascade-Shift=Id, |K|-|N+(K)|=t-3 -> +inf, 6perm_sh collapses to 3t/(3t+9) -> 1, FSQK=1")

    # 3. Verify Minimal Oriented Source-Free 3-Acyclic CEs:
    #    (a) n=5 Comp-Stage Invalid & 6perm_sh SQK CE (min|Q|=3 > 2)
    D5a = Digraph(5, [(0, 1), (0, 3), (2, 0), (2, 1), (2, 4), (3, 2), (4, 0)])
    A5a = [{0, 3}, {1, 4}, {2}]
    assert D5a.is_oriented() and D5a.is_source_free() and all(D5a.is_acyclic(a) for a in A5a)
    F5a_raw = get_6perm_qks(D5a, A5a, do_shift=False)
    Q0 = F5a_raw[0]
    Qcomp = stage3_qk.__wrapped__ if hasattr(stage3_qk, "__wrapped__") else None
    # Compute complement-stage QK directly without asserting D.is_qk
    K1c = D5a.dag_out_kernel(A5a[0] - Q0)
    K2c = D5a.dag_out_kernel((A5a[1] - Q0) - D5a.nplus(K1c))
    K3c = D5a.dag_out_kernel((A5a[2] - Q0) - D5a.nplus(K1c | K2c))
    Qc = K3c | (K2c - D5a.nplus(K3c)) | (K1c - D5a.nplus(K3c | (K2c - D5a.nplus(K3c))))
    assert not D5a.is_qk(Qc), "Expected Complement-Stage QK to be invalid on D5a"
    F5a_sh = get_6perm_qks(D5a, A5a, do_shift=True)
    assert min(len(Q) for Q in F5a_sh) == 3 > 5 // 2
    print("[PASS] 3(a). Minimal n=5 oriented sf 3-acyclic D5a: Complement-Stage QK invalid & 6perm_sh min|Q|=3 > 2")

    #    (b) n=5 6perm_sh WLQK = 0
    D5b = Digraph(5, [(0, 2), (0, 3), (1, 0), (1, 2), (1, 4), (2, 3), (2, 4), (3, 1), (4, 0)])
    A5b = [{0, 3}, {1, 4}, {2}]
    assert D5b.is_oriented() and D5b.is_source_free() and all(D5b.is_acyclic(a) for a in A5b)
    F5b_sh = get_6perm_qks(D5b, A5b, do_shift=True)
    uncov_5b = set(range(5)) - set().union(*(D5b.nplus_closed(Q) for Q in F5b_sh))
    assert len(uncov_5b) >= 1, "Expected vertex with 0 coverage across all 6 shifted QKs"
    print(f"[PASS] 3(b). Minimal n=5 oriented sf 3-acyclic D5b: 6perm_sh WLQK = 0 (uncovered vertex set {sorted(uncov_5b)})")

    #    (c) n=6 6perm_raw WLQK = 0
    D6 = Digraph(6, [(0, 3), (0, 4), (0, 5), (1, 0), (1, 2), (2, 4), (2, 5), (3, 4), (4, 5), (5, 1), (5, 3)])
    A6 = [{0, 3}, {1, 4}, {2, 5}]
    assert D6.is_oriented() and D6.is_source_free() and all(D6.is_acyclic(a) for a in A6)
    F6_raw = get_6perm_qks(D6, A6, do_shift=False)
    uncov_6 = set(range(6)) - set().union(*(D6.nplus_closed(Q) for Q in F6_raw))
    assert len(uncov_6) >= 1, "Expected vertex with 0 coverage across all 6 raw QKs"
    print(f"[PASS] 3(c). Minimal n=6 oriented sf 3-acyclic D6: 6perm_raw WLQK = 0 (uncovered vertex set {sorted(uncov_6)})")

    #    (d) n=7 oriented Shifted Full-Lift SQK CE & n=7 digon Raw Full-Lift SQK CE
    D7s = Digraph(7, [(0, 5), (0, 6), (2, 0), (3, 1), (3, 2), (4, 0), (4, 3), (5, 3), (5, 4), (6, 5)])
    A7s = [{0, 3, 6}, {1, 4}, {2, 5}]
    assert D7s.is_oriented() and D7s.is_source_free() and all(D7s.is_acyclic(a) for a in A7s)
    F7s_lift = full_lift_family(D7s, A7s, do_shift=True)
    assert min(len(Q) for Q in F7s_lift) == 4 > 7 // 2
    D7d = Digraph(7, [(0, 3), (0, 6), (1, 3), (1, 4), (2, 4), (3, 1), (3, 2), (3, 5), (3, 6), (4, 0), (4, 3), (5, 3), (5, 4), (5, 6), (6, 1)])
    A7d = [{0, 3, 6}, {1, 4}, {2, 5}]
    assert D7d.is_source_free() and all(D7d.is_acyclic(a) for a in A7d)
    F7d_lift = full_lift_family(D7d, A7d, do_shift=False)
    assert min(len(Q) for Q in F7d_lift) == 4 > 7 // 2
    print("[PASS] 3(d). Minimal n=7 sf 3-acyclic D7s (oriented, Shifted Full-Lift min|Q|=4>3) & D7d (digons, Raw Full-Lift min|Q|=4>3)")

    # 4. Verify Benchmark 3-Acyclic Digraphs (exact Fraction primal certificates):
    #    (a) P_7 (n=7) and P_7^+ (n=14)
    P7_arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    P7 = Digraph(7, P7_arcs)
    A_P7 = [{0, 1, 2}, {3, 4, 5}, {6}]
    assert P7.is_oriented() and P7.is_strongly_connected() and all(P7.is_acyclic(a) for a in A_P7)
    F_P7_6raw = get_6perm_qks(P7, A_P7, do_shift=False)
    assert len(F_P7_6raw) == 3
    # Vertex 6 is covered by only 1 of the 3 QKs => uniform/optimal WLQK = 1/3
    cov_counts_P7 = [sum(1 for Q in F_P7_6raw if v in P7.nplus_closed(Q)) for v in range(7)]
    assert min(cov_counts_P7) == 1
    # P_7^+ (n=14)
    P7p = Digraph(14, P7_arcs + [(i, 7 + i) for i in range(7)])
    A_P7p = [{0, 1, 2, 7, 8, 9}, {3, 4, 5, 10, 11, 12}, {6, 13}]
    assert P7p.is_oriented() and P7p.is_source_free() and all(P7p.is_acyclic(a) for a in A_P7p)
    Qs_P7p = P7p.all_qks()
    assert len(Qs_P7p) == 56
    # Verify 0 disjoint QK pairs on P_7^+
    assert all(len(Q1 & Q2) >= 1 for Q1 in Qs_P7p for Q2 in Qs_P7p)
    # Exact 7-QK primal certificate: FSQK <= 3/7, WLQK >= 4/7, Triple-Disjoint Q_0 & Q_1 & Q_2 == empty
    Q_P7p_7 = [frozenset({i} | {7 + j for j in range(7) if j not in P7.nplus_closed({i})}) for i in range(7)]
    assert all(P7p.is_qk(Q) for Q in Q_P7p_7)
    assert len(Q_P7p_7[0] & Q_P7p_7[1] & Q_P7p_7[2]) == 0
    verify_fsqk_primal(14, Q_P7p_7, [Fraction(1, 7)] * 7, Fraction(3, 7))
    verify_wlqk_primal(P7p, Q_P7p_7, [Fraction(1, 7)] * 7, Fraction(4, 7))
    print("[PASS] 4(a). P_7 (n=7, 6perm_raw WLQK=1/3) & P_7^+ (n=14, 56 QKs, 0 disj pairs, ALL-QK FSQK<=3/7, WLQK>=4/7, Triple-Disj OK)")

    #    (b) C_15(1,2,4,8) (n=15, oriented SC 4-regular 3-acyclic)
    C15 = Digraph(15, [(i, (i + d) % 15) for i in range(15) for d in (1, 2, 4, 8)])
    A_C15 = [set(range(0, 5)), set(range(5, 10)), set(range(10, 15))]
    assert C15.is_oriented() and C15.is_strongly_connected() and all(C15.is_acyclic(a) for a in A_C15)
    # Size-2 QKs {i, (i+5)%15}? Check!
    Q_C15_15 = [frozenset({i, (i + 5) % 15}) for i in range(15)]
    assert all(C15.is_qk(Q) for Q in Q_C15_15)
    verify_fsqk_primal(15, Q_C15_15, [Fraction(1, 15)] * 15, Fraction(2, 15))
    # Size-3 1-dominating QKs {i, i+5, i+10} give WLQK = 1
    Q_C15_dom = [frozenset({i, i + 5, i + 10}) for i in range(5)]
    assert all(C15.is_qk(Q) and C15.nplus_closed(Q) == set(range(15)) for Q in Q_C15_dom)
    verify_wlqk_primal(C15, Q_C15_dom, [Fraction(1, 5)] * 5, Fraction(1, 1))
    print("[PASS] 4(b). C_15(1,2,4,8) (n=15, oriented SC 3-acyclic): FSQK<=2/15, WLQK=1")

    #    (c) O(T_5, m) for m=4,5 (n=25,30) & O(P_7, m) for m=2,3 (n=21,28)
    for m in (4, 5):
        n = 5 * (1 + m)
        T5_arcs = [(i, (i + d) % 5) for i in range(5) for d in (1, 2)]
        arcs = T5_arcs + [(i, 5 + i * m + r) for i in range(5) for r in range(m)]
        D = Digraph(n, arcs)
        Q_5 = [frozenset({i} | {5 + j * m + r for j in range(5) if j not in {i, (i + 1) % 5, (i + 2) % 5} for r in range(m)}) for i in range(5)]
        assert all(D.is_qk(Q) and len(Q) == 1 + 2 * m <= n // 2 for Q in Q_5)
        verify_fsqk_primal(n, Q_5, [Fraction(1, 5)] * 5, Fraction(2, 5))
        verify_wlqk_primal(D, Q_5, [Fraction(1, 5)] * 5, Fraction(3, 5))
    for m in (2, 3):
        n = 7 * (1 + m)
        arcs = P7_arcs + [(i, 7 + i * m + r) for i in range(7) for r in range(m)]
        D = Digraph(n, arcs)
        Q_7 = [frozenset({i} | {7 + j * m + r for j in range(7) if j not in P7.nplus_closed({i}) for r in range(m)}) for i in range(7)]
        assert all(D.is_qk(Q) and len(Q) == 1 + 3 * m <= n // 2 for Q in Q_7)
        verify_fsqk_primal(n, Q_7, [Fraction(1, 7)] * 7, Fraction(3, 7))
        verify_wlqk_primal(D, Q_7, [Fraction(1, 7)] * 7, Fraction(4, 7))
    print("[PASS] 4(c). O(T_5, 4/5) (n=25/30: FSQK<=2/5, WLQK>=3/5) & O(P_7, 2/3) (n=21/28: 3-acyclic, FSQK<=3/7, WLQK>=4/7)")

    print("\nALL EXACT FRACTION/INTEGER VERIFICATIONS PASSED (exit 0).")


if __name__ == "__main__":
    main()
