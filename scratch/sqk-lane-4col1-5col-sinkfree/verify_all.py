#!/usr/bin/env python3
"""
Exact integer / Fraction verifier for Lane:
  Sink-Free 4-Colorable + 1 Vertex, 5-Colorable, & Bipartite+Acyclic+IS
  Upgrade A+B Frontier, Universal Reductions, and Exact Full FSQK / Disjoint PC.

Zero external dependencies; pure Python 3 exact arithmetic.
"""

from fractions import Fraction
import random
import sys


# ---------------------------------------------------------------------------
# Bitmask digraph primitives
# ---------------------------------------------------------------------------
def build_graph(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    return out, inn


def is_source_free(n, inn):
    return all(inn[i] != 0 for i in range(n))


def is_sink_free(n, out):
    return all(out[i] != 0 for i in range(n))


def is_oriented(n, out, inn):
    return all((out[i] & inn[i]) == 0 for i in range(n))


def is_strongly_connected(n, out, inn):
    if n == 0:
        return True
    full = (1 << n) - 1
    for adj in (out, inn):
        vis = 1
        stack = [0]
        while stack:
            u = stack.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lsb = nxt & -nxt
                v = lsb.bit_length() - 1
                vis |= lsb
                stack.append(v)
                nxt ^= lsb
        if vis != full:
            return False
    return True


def is_proper_coloring(n, out, cols):
    for u in range(n):
        m = out[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if cols[u] == cols[v]:
                return False
            m ^= lsb
    return True


def nplus_open(S, out):
    res = 0
    m = S
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= out[u]
        m ^= lsb
    return res


def nplus_closed(S, out):
    return S | nplus_open(S, out)


def nplus2_closed(S, out):
    return nplus_closed(nplus_closed(S, out), out)


def is_independent(S, out):
    return (nplus_open(S, out) & S) == 0


def is_qk(n, out, Q):
    full = (1 << n) - 1
    return is_independent(Q, out) and nplus2_closed(Q, out) == full


def is_disj_pc(n, out, Q1, Q2):
    full = (1 << n) - 1
    return (
        (Q1 & Q2) == 0
        and is_qk(n, out, Q1)
        and is_qk(n, out, Q2)
        and (nplus_closed(Q1, out) | nplus_closed(Q2, out)) == full
    )


def enum_out_kernels(out, inn, mask):
    res = []

    def dfs(K, dom, avail):
        rem = mask & ~dom
        if rem == 0:
            res.append(K)
            return
        best_cnt = 10**9
        best_cand = 0
        t = rem
        while t:
            lsb = t & -t
            v = lsb.bit_length() - 1
            t ^= lsb
            cand = (inn[v] | lsb) & avail
            c = cand.bit_count()
            if c == 0:
                return
            if c < best_cnt:
                best_cnt = c
                best_cand = cand
                if c == 1:
                    break
        cur_avail = avail
        while best_cand:
            lsb = best_cand & -best_cand
            u = lsb.bit_length() - 1
            best_cand ^= lsb
            dfs(
                K | lsb,
                dom | ((out[u] | lsb) & mask),
                cur_avail & ~(out[u] | inn[u] | lsb),
            )
            cur_avail &= ~lsb

    dfs(0, 0, mask)
    return res


def check_Wprime_upgA(out, inn, Wprime, R):
    """Return True iff D[W'] has a QK Q_{W'} that 2-dominates R in D."""
    if enum_out_kernels(out, inn, Wprime):
        return True
    w_n2 = {}
    d_n2 = {}
    adj_w = {}
    t = Wprime
    while t:
        lsb = t & -t
        u = lsb.bit_length() - 1
        t ^= lsb
        n1_w = (out[u] | lsb) & Wprime
        w_n2[u] = n1_w | (nplus_open(n1_w, out) & Wprime)
        d_n2[u] = nplus2_closed(lsb, out) & R
        adj_w[u] = (out[u] | inn[u] | lsb) & Wprime

    found = [False]

    def dfs(domW, domR, avail):
        if found[0]:
            return
        remW = Wprime & ~domW
        remR = R & ~domR
        if remW == 0 and remR == 0:
            found[0] = True
            return
        best_cnt = 10**9
        best_cand = 0
        # Check remR
        tr = remR
        while tr:
            lsb = tr & -tr
            tr ^= lsb
            cand = 0
            ta = avail
            while ta:
                ulsb = ta & -ta
                u = ulsb.bit_length() - 1
                ta ^= ulsb
                if d_n2[u] & lsb:
                    cand |= ulsb
            c = cand.bit_count()
            if c == 0:
                return
            if c < best_cnt:
                best_cnt = c
                best_cand = cand
                if c == 1:
                    break
        if best_cnt > 1:
            tw = remW
            while tw:
                lsb = tw & -tw
                tw ^= lsb
                cand = 0
                ta = avail
                while ta:
                    ulsb = ta & -ta
                    u = ulsb.bit_length() - 1
                    ta ^= ulsb
                    if w_n2[u] & lsb:
                        cand |= ulsb
                c = cand.bit_count()
                if c == 0:
                    return
                if c < best_cnt:
                    best_cnt = c
                    best_cand = cand
                    if c == 1:
                        break
        cur_avail = avail
        while best_cand:
            ulsb = best_cand & -best_cand
            u = ulsb.bit_length() - 1
            best_cand ^= ulsb
            dfs(domW | w_n2[u], domR | d_n2[u], cur_avail & ~adj_w[u])
            if found[0]:
                return
            cur_avail &= ~ulsb

    dfs(0, 0, Wprime)
    return found[0]


def test_split_upgAB(out, inn, A1, A2, A3):
    tA1 = A1 | (A2 & ~nplus_open(A1, out))
    tA2 = A2 & nplus_open(A1, out)
    tA1p = tA1 | (A3 & ~nplus_open(tA1, out))
    A3p = A3 & nplus_open(tA1, out)
    W = tA2 | A3p
    U = tA1p & ~nplus_open(W, out)
    KUs = enum_out_kernels(out, inn, U)
    assert len(KUs) > 0, "U must be OKP and have at least one out-kernel"
    for KU in KUs:
        Wprime = W & ~nplus_open(KU, out)
        R = tA1p & ~nplus2_closed(KU, out)
        if check_Wprime_upgA(out, inn, Wprime, R):
            return True
    return False


def mask_from_set(S):
    m = 0
    for u in S:
        m |= (1 << u)
    return m


# ---------------------------------------------------------------------------
# Exact rational LP (Phase I + Phase II Simplex over Fraction)
# Computes exact min t s.t. sum_j A[i][j] x_j <= t (all i), sum_j x_j = 1, x_j >= 0
# For Full FSQK: A[v][Q] = 1 if v in Q else 0.
# ---------------------------------------------------------------------------
def exact_full_fsqk(n, qks):
    """
    Solve min t s.t. sum_{q: v in q} lam_q <= t, sum_q lam_q = 1, lam_q >= 0.
    Equivalently: max sum_q y_q s.t. sum_{q: v in q} y_q <= 1, y_q >= 0; then t* = 1 / (max sum y_q).
    Using exact Fraction Simplex!
    """
    m = n  # constraints
    k = len(qks)
    # Standard form: A y + s = 1, max 1^T y
    # Tableau of size (m+1) x (k + m + 1): rows 0..m-1 are constraints, row m is objective (-1^T y)
    tab = [[Fraction(0)] * (k + m + 1) for _ in range(m + 1)]
    for v in range(m):
        for j, Q in enumerate(qks):
            if (Q >> v) & 1:
                tab[v][j] = Fraction(1)
        tab[v][k + v] = Fraction(1)
        tab[v][k + m] = Fraction(1)
    for j in range(k):
        tab[m][j] = Fraction(-1)
    basis = [k + v for v in range(m)]

    while True:
        # Bland's rule: first column with negative reduced cost
        col = -1
        for j in range(k + m):
            if tab[m][j] < 0:
                col = j
                break
        if col == -1:
            break
        # Ratio test
        row = -1
        best_ratio = None
        for i in range(m):
            if tab[i][col] > 0:
                r = tab[i][k + m] / tab[i][col]
                if best_ratio is None or r < best_ratio or (r == best_ratio and basis[i] < basis[row]):
                    best_ratio = r
                    row = i
        assert row != -1, "Unbounded LP"
        # Pivot
        piv = tab[row][col]
        tab[row] = [x / piv for x in tab[row]]
        for i in range(m + 1):
            if i != row and tab[i][col] != 0:
                f = tab[i][col]
                tab[i] = [tab[i][c] - f * tab[row][c] for c in range(k + m + 1)]
        basis[row] = col

    opt_sum_y = tab[m][k + m]
    assert opt_sum_y > 0
    # Extract primal lambda and dual w for independent verification!
    y = [Fraction(0)] * k
    for i in range(m):
        if basis[i] < k:
            y[basis[i]] = tab[i][k + m]
    lam = [yi / opt_sum_y for yi in y]
    t_star = Fraction(1) / opt_sum_y
    # Dual variables are tab[m][k + v]
    dual_u = [tab[m][k + v] for v in range(m)]
    w = [u / opt_sum_y for u in dual_u]

    # Independent primal & dual checks
    assert sum(lam) == 1 and all(x >= 0 for x in lam)
    for v in range(m):
        load = sum(lam[j] for j, Q in enumerate(qks) if (Q >> v) & 1)
        assert load <= t_star
    assert sum(w) == 1 and all(x >= 0 for x in w)
    for Q in qks:
        wq = sum(w[v] for v in range(m) if (Q >> v) & 1)
        assert wq >= t_star
    return t_star


def enum_all_qks_bruteforce(n, out):
    """Exhaustive 2^n enumeration for n <= 14."""
    full = (1 << n) - 1
    qks = []
    for mask in range(1, 1 << n):
        if is_independent(mask, out) and nplus2_closed(mask, out) == full:
            qks.append(mask)
    return qks


def find_disj_pc_witness(n, out, inn):
    """Find an explicit Disjoint PC pair (Q1, Q2) by exact backtracking."""
    full = (1 << n) - 1
    n1 = [out[u] | (1 << u) for u in range(n)]
    n2 = [nplus2_closed(1 << u, out) for u in range(n)]
    adj = [out[u] | inn[u] | (1 << u) for u in range(n)]

    def find_q2(Q1, d1):
        must1 = full & ~d1
        res = [None]
        def dfs2(Q2, c1, c2, av):
            if res[0] is not None: return
            r1, r2 = must1 & ~c1, full & ~c2
            if r1 == 0 and r2 == 0: res[0] = Q2; return
            bc, bcnt = 0, 10**9
            t = r1 if r1 else r2
            while t:
                lsb = t & -t; v = lsb.bit_length() - 1; t ^= lsb
                cand = ((inn[v] | lsb) & av) if r1 else 0
                if not r1:
                    ta = av
                    while ta:
                        ul = ta & -ta; u = ul.bit_length() - 1; ta ^= ul
                        if n2[u] & lsb: cand |= ul
                c = cand.bit_count()
                if c == 0: return
                if c < bcnt: bcnt, bc = c, cand
                if c == 1: break
            cur = av
            while bc:
                ul = bc & -bc; u = ul.bit_length() - 1; bc ^= ul
                dfs2(Q2 | ul, c1 | n1[u], c2 | n2[u], cur & ~adj[u])
                if res[0] is not None: return
                cur &= ~ul
        dfs2(0, 0, 0, full & ~Q1)
        return res[0]

    ans = [None]
    def dfs1(Q1, c1, c2, av):
        if ans[0] is not None: return
        r2 = full & ~c2
        if r2 == 0:
            q2 = find_q2(Q1, c1)
            if q2 is not None: ans[0] = (Q1, q2)
            return
        bc, bcnt = 0, 10**9
        t = r2
        while t:
            lsb = t & -t; t ^= lsb
            cand, ta = 0, av
            while ta:
                ul = ta & -ta; u = ul.bit_length() - 1; ta ^= ul
                if n2[u] & lsb: cand |= ul
            c = cand.bit_count()
            if c == 0: return
            if c < bcnt: bcnt, bc = c, cand
            if c == 1: break
        cur = av
        while bc:
            ul = bc & -bc; u = ul.bit_length() - 1; bc ^= ul
            dfs1(Q1 | ul, c1 | n1[u], c2 | n2[u], cur & ~adj[u])
            if ans[0] is not None: return
            cur &= ~ul
    dfs1(0, 0, 0, full)
    return ans[0]


# ---------------------------------------------------------------------------
# SUITE 1: Constructive Verification of Theorems 1, 2, 3
# ---------------------------------------------------------------------------
def suite1_theorems():
    print("=== SUITE 1: Constructive Verification of Theorems 1, 2, 3 ===")
    rng = random.Random(2026)

    # Theorem 1: Universal Digon-Sink Reduction (N+(p) <= N-(p))
    t1_tests = 0
    for trial in range(100):
        n0 = rng.randint(5, 8)
        # Random 2-KP (4-colorable) base D0 so it's guaranteed to have Disjoint PC
        cols = [i % 4 for i in range(n0)]
        arcs = []
        for u in range(n0):
            for v in range(u + 1, n0):
                if cols[u] == cols[v]:
                    continue
                m = rng.randint(0, 3)
                if m in (1, 3):
                    arcs.append((u, v))
                if m in (2, 3):
                    arcs.append((v, u))
        out0, inn0 = build_graph(n0, arcs)
        if not is_source_free(n0, inn0):
            continue
        qks0 = enum_all_qks_bruteforce(n0, out0)
        pc_pair = None
        for i in range(len(qks0)):
            for j in range(i + 1, len(qks0)):
                if is_disj_pc(n0, out0, qks0[i], qks0[j]):
                    pc_pair = (qks0[i], qks0[j])
                    break
            if pc_pair:
                break
        if not pc_pair:
            continue
        Q1, Q2 = pc_pair
        # Attach digon-sink p with nonempty N-(p) and N+(p) <= N-(p)
        p = n0
        in_p = [u for u in range(n0) if rng.random() < 0.4]
        if not in_p:
            in_p = [rng.randrange(n0)]
        out_p = [u for u in in_p if rng.random() < 0.6]
        arcs_new = list(arcs) + [(u, p) for u in in_p] + [(p, u) for u in out_p]
        out, inn = build_graph(n0 + 1, arcs_new)
        # Apply Theorem 1 construction!
        u_hit = in_p[0]
        if (nplus_closed(Q1, out0) >> u_hit) & 1:
            Qa, Qb = Q1, Q2
        else:
            Qa, Qb = Q2, Q1
        if (inn[p] & Qb) != 0:
            Q1p, Q2p = Qa, Qb
        else:
            Q1p, Q2p = Qa, Qb | (1 << p)
        assert is_disj_pc(n0 + 1, out, Q1p, Q2p), "Theorem 1 construction failed!"
        t1_tests += 1
    print(f"  [PASS] Theorem 1 (Universal Digon-Sink Reduction): {t1_tests}/{t1_tests} constructive checks passed")

    # Theorem 2: Universal Source-Free OKP & Directed-Cycle Sink-Set Reduction
    t2_tests = 0
    for trial in range(100):
        n0 = rng.randint(5, 7)
        cols = [i % 4 for i in range(n0)]
        arcs = []
        for u in range(n0):
            for v in range(u + 1, n0):
                if cols[u] == cols[v]:
                    continue
                m = rng.randint(0, 3)
                if m in (1, 3):
                    arcs.append((u, v))
                if m in (2, 3):
                    arcs.append((v, u))
        out0, inn0 = build_graph(n0, arcs)
        if not is_source_free(n0, inn0):
            continue
        qks0 = enum_all_qks_bruteforce(n0, out0)
        pc_pair = None
        for i in range(len(qks0)):
            for j in range(i + 1, len(qks0)):
                if is_disj_pc(n0, out0, qks0[i], qks0[j]):
                    pc_pair = (qks0[i], qks0[j])
                    break
            if pc_pair:
                break
        if not pc_pair:
            continue
        Q1, Q2 = pc_pair
        # Attach either a source-free bipartite sink set S (even cycle C4 or random sf bipartite) OR odd cycle C3/C5
        kind = trial % 2
        if kind == 0:
            # Source-free bipartite C4 (or with extra bipartite arcs)
            s_sz = 4
            s_arcs = [(n0, n0+1), (n0+1, n0+2), (n0+2, n0+3), (n0+3, n0)]
            if rng.random() < 0.5:
                s_arcs.append((n0, n0+3))
        else:
            # Odd cycle C3 or C5
            s_sz = 3 if rng.random() < 0.5 else 5
            s_arcs = [(n0 + i, n0 + ((i + 1) % s_sz)) for i in range(s_sz)]
        # Add random arcs from D0 into S (ZERO arcs from S to D0!)
        cross = [(u, n0 + j) for u in range(n0) for j in range(s_sz) if rng.random() < 0.25]
        out, inn = build_graph(n0 + s_sz, list(arcs) + s_arcs + cross)
        S = ((1 << s_sz) - 1) << n0
        S1 = S & ~nplus_open(Q1, out)
        if kind == 0:
            K1 = enum_out_kernels(out, inn, S1)[0]
            S2 = (S & ~K1) & ~nplus_open(Q2, out)
            K2 = enum_out_kernels(out, inn, S2)[0]
            Q1p, Q2p = Q1 | K1, Q2 | K2
        else:
            if S1 == S:
                # Odd cycle QK {0, 2, ..., s_sz-3}
                K1 = sum(1 << (n0 + i) for i in range(0, s_sz - 1, 2))
                S2 = (S & ~K1) & ~nplus_open(Q2, out)
                K2 = enum_out_kernels(out, inn, S2)[0]
                Q1p, Q2p = Q1 | K1, Q2 | K2
            else:
                K1 = enum_out_kernels(out, inn, S1)[0]
                if K1 != 0:
                    S2 = (S & ~K1) & ~nplus_open(Q2, out)
                    K2 = enum_out_kernels(out, inn, S2)[0]
                    Q1p, Q2p = Q1 | K1, Q2 | K2
                else:
                    # S <= N+(Q1): take any QK of S2
                    S2 = S & ~nplus_open(Q2, out)
                    if S2 == S:
                        K2 = sum(1 << (n0 + i) for i in range(0, s_sz - 1, 2))
                    else:
                        K2 = enum_out_kernels(out, inn, S2)[0]
                    Q1p, Q2p = Q1, Q2 | K2
        assert is_disj_pc(n0 + s_sz, out, Q1p, Q2p), "Theorem 2 construction failed!"
        t2_tests += 1
    print(f"  [PASS] Theorem 2 (Source-Free OKP & Directed-Cycle Sink-Set Reduction): {t2_tests}/{t2_tests} constructive checks passed")

    # Theorem 3: Exact A1={r} Closure Criterion (r in K_U => W' <= A3' is bipartite => out-kernel exists)
    t3_tests = 0
    for trial in range(600):
        n = 10
        cols = [i % 4 for i in range(9)] + [4]
        arcs = []
        for u in range(n):
            for v in range(u + 1, n):
                if cols[u] == cols[v]:
                    continue
                m = rng.randint(0, 3)
                if m in (1, 3):
                    arcs.append((u, v))
                if m in (2, 3):
                    arcs.append((v, u))
        out, inn = build_graph(n, arcs)
        if not is_source_free(n, inn):
            continue
        C = [0] * 5
        for i, c in enumerate(cols):
            C[c] |= (1 << i)
        A1, A2, A3 = C[4], C[0] | C[1], C[2] | C[3]
        tA1 = A1 | (A2 & ~nplus_open(A1, out))
        tA2 = A2 & nplus_open(A1, out)
        tA1p = tA1 | (A3 & ~nplus_open(tA1, out))
        A3p = A3 & nplus_open(tA1, out)
        W = tA2 | A3p
        U = tA1p & ~nplus_open(W, out)
        KUs = enum_out_kernels(out, inn, U)
        for KU in KUs:
            if (KU >> 9) & 1:
                Wprime = W & ~nplus_open(KU, out)
                assert (Wprime & tA2) == 0, "Theorem 3 invariant violated!"
                assert (Wprime & ~A3p) == 0, "Theorem 3 invariant violated!"
                KWs = enum_out_kernels(out, inn, Wprime)
                assert len(KWs) > 0, "Bipartite W' must have an out-kernel!"
                t3_tests += 1
                break
    print(f"  [PASS] Theorem 3 (A1={{r}} r in K_U => W' <= A3' Bipartite Closure): {t3_tests} triggered instances verified")


# ---------------------------------------------------------------------------
# SUITE 2: Exact Verification of All 5 Strongly Connected Upgrade A+B Obstructions
# ---------------------------------------------------------------------------
def suite2_obstructions():
    print("\n=== SUITE 2: Exact Verification of All 5 Strongly Connected Upgrade A+B Obstructions ===")

    # 1. Min_4col1_SC_ori_0of18 (n=22, oriented, SC, 4-col+1v)
    n1 = 22
    cols1 = [0,1,2,3,0,1,2,3,0,4,0,1,2,0,0,0,1,0,0,0,1,0]
    arcs1 = [
        (0,1),(0,7),(1,3),(1,6),(1,7),(1,13),(2,0),(2,4),(2,5),(2,14),(3,4),(3,6),(3,8),(3,15),
        (4,1),(4,9),(4,16),(5,0),(5,3),(5,4),(5,8),(5,17),(6,4),(6,5),(6,9),(6,18),
        (7,2),(7,4),(7,6),(7,9),(7,19),(8,1),(8,6),(8,20),(9,1),(9,2),(9,3),(9,5),(9,8),(9,21),
        (10,1),(10,11),(11,12),(12,10),(13,11),(14,11),(15,11),(16,10),(17,11),(18,11),(19,11),(20,10),(21,11)
    ]
    out1, inn1 = build_graph(n1, arcs1)
    assert is_source_free(n1, inn1) and is_sink_free(n1, out1) and is_strongly_connected(n1, out1, inn1)
    assert is_oriented(n1, out1, inn1) and is_proper_coloring(n1, out1, cols1)
    assert cols1.count(4) == 1
    C1 = [0] * 5
    for i, c in enumerate(cols1):
        C1[c] |= (1 << i)
    pairs = [(0,1,2,3),(0,2,1,3),(0,3,1,2),(2,3,0,1),(1,3,0,2),(1,2,0,3)]
    pass1 = 0
    for a, b, c, d in pairs:
        P, Q = C1[a] | C1[b], C1[c] | C1[d]
        for sp in [(P, Q, C1[4]), (P, C1[4], Q), (C1[4], P, Q)]:
            if test_split_upgAB(out1, inn1, *sp):
                pass1 += 1
    assert pass1 == 0, f"Expected 0/18, got {pass1}/18"
    pc1 = find_disj_pc_witness(n1, out1, inn1)
    assert pc1 is not None and is_disj_pc(n1, out1, pc1[0], pc1[1])
    q1_1 = [i for i in range(n1) if (pc1[0] >> i) & 1]
    q2_1 = [i for i in range(n1) if (pc1[1] >> i) & 1]
    print(f"  [PASS] Min_4col1_SC_ori_0of18 (n=22, ori, SC, 4-col+1v): Upgrade A+B = {pass1}/18, Disj PC = {q1_1} & {q2_1}")

    # 2. CE23_5col_SC_ori (n=23, oriented, SC, 5-col)
    n2 = 23
    cols2 = [0,1,2,3,4,0,1,2,3,4,0,1,2,1,0,0,0,0,1,0,0,0,0]
    arcs2 = [
        (0,2),(0,3),(0,13),(1,0),(1,2),(1,14),(2,3),(2,4),(2,5),(2,9),(2,15),
        (3,1),(3,7),(3,9),(3,16),(4,1),(4,3),(4,6),(4,7),(4,17),(5,4),(5,7),(5,18),
        (6,5),(6,8),(6,19),(7,6),(7,8),(7,9),(7,20),(8,1),(8,2),(8,4),(8,5),(8,21),
        (9,0),(9,1),(9,22),(10,2),(10,11),(11,12),(12,10),(13,10),(14,11),(15,11),
        (16,11),(17,11),(18,10),(19,11),(20,11),(21,11),(22,11)
    ]
    out2, inn2 = build_graph(n2, arcs2)
    assert is_source_free(n2, inn2) and is_sink_free(n2, out2) and is_strongly_connected(n2, out2, inn2)
    assert is_oriented(n2, out2, inn2) and is_proper_coloring(n2, out2, cols2)
    C2 = [0] * 5
    for i, c in enumerate(cols2):
        C2[c] |= (1 << i)
    pass2_30 = 0
    for s in range(5):
        rem = [x for x in range(5) if x != s]
        for a, b, c, d in pairs:
            P, Q = C2[rem[a]] | C2[rem[b]], C2[rem[c]] | C2[rem[d]]
            if test_split_upgAB(out2, inn2, P, Q, C2[s]):
                pass2_30 += 1
    assert pass2_30 == 0
    pc2 = find_disj_pc_witness(n2, out2, inn2)
    assert pc2 is not None and is_disj_pc(n2, out2, pc2[0], pc2[1])
    q1_2 = [i for i in range(n2) if (pc2[0] >> i) & 1]
    q2_2 = [i for i in range(n2) if (pc2[1] >> i) & 1]
    print(f"  [PASS] CE23_5col_SC_ori (n=23, ori, SC, 5-col): Upgrade A+B = 0/30, Disj PC = {q1_2} & {q2_2}")

    # 3. CE20_5col_SC_digon (n=20, SC, 5-col, digons)
    n3 = 20
    cols3 = [0,1,2,3,4,0,1,2,3,4,1,2,3,4,0,1,2,3,4,0]
    arcs3 = [
        (0,2),(0,3),(0,10),(1,0),(1,2),(1,8),(1,11),(2,3),(2,5),(2,6),(2,9),(2,12),
        (3,1),(3,9),(3,13),(4,6),(4,7),(4,14),(5,1),(5,3),(5,4),(5,7),(5,15),
        (6,5),(6,8),(6,16),(7,6),(7,8),(7,17),(8,4),(8,5),(8,18),(9,0),(9,1),(9,19),
        (10,0),(11,1),(12,2),(13,3),(14,4),(15,5),(16,6),(17,7),(18,8),(19,9)
    ]
    out3, inn3 = build_graph(n3, arcs3)
    assert is_source_free(n3, inn3) and is_sink_free(n3, out3) and is_strongly_connected(n3, out3, inn3)
    assert not is_oriented(n3, out3, inn3) and is_proper_coloring(n3, out3, cols3)
    C3 = [0] * 5
    for i, c in enumerate(cols3):
        C3[c] |= (1 << i)
    pass3_30 = 0
    for s in range(5):
        rem = [x for x in range(5) if x != s]
        for a, b, c, d in pairs:
            P, Q = C3[rem[a]] | C3[rem[b]], C3[rem[c]] | C3[rem[d]]
            if test_split_upgAB(out3, inn3, P, Q, C3[s]):
                pass3_30 += 1
    assert pass3_30 == 0
    # Verify exact Disjoint PC witness AND Theorem 1 digon-sink property on vertices 10..19!
    assert is_disj_pc(n3, out3, mask_from_set([0,5,16,18,19]), mask_from_set([2,7,10,11,13,14]))
    for p in range(10, 20):
        assert (out3[p] & ~inn3[p]) == 0, "Vertices 10..19 must be digon-sinks!"
    print(f"  [PASS] CE20_5col_SC_digon (n=20, digon, SC, 5-col): Upgrade A+B = 0/30, Disj PC verified, closed by Thm 1")

    # 4. CE25_3col_Nminus_SC_ori_0of36 (n=25, oriented, SC, 4-col+1v, N-(r) misses C3)
    n4 = 25
    cols4 = [0,1,2,3,0,1,2,3,0,1,4,0,1,2,1,2,3,0,1,2,3,0,1,2,0]
    arcs4 = [
        (0,6),(0,9),(0,14),(1,4),(1,8),(1,15),(2,0),(2,1),(2,3),(2,8),(2,9),(2,16),
        (3,1),(3,4),(3,9),(3,17),(4,2),(4,5),(4,6),(4,18),(5,6),(5,19),(6,9),(6,10),(6,20),
        (7,0),(7,1),(7,5),(7,6),(7,8),(7,21),(8,3),(8,5),(8,6),(8,9),(8,10),(8,22),
        (9,4),(9,7),(9,10),(9,23),(10,0),(10,2),(10,3),(10,4),(10,5),(10,7),(10,24),
        (11,2),(11,12),(12,13),(13,11),(14,11),(15,11),(16,11),(17,12),(18,11),(19,11),
        (20,11),(21,12),(22,11),(23,11),(24,12)
    ]
    out4, inn4 = build_graph(n4, arcs4)
    assert is_source_free(n4, inn4) and is_sink_free(n4, out4) and is_strongly_connected(n4, out4, inn4)
    assert is_oriented(n4, out4, inn4) and is_proper_coloring(n4, out4, cols4)
    C4 = [0] * 5
    for i, c in enumerate(cols4):
        C4[c] |= (1 << i)
    assert (inn4[10] & C4[3]) == 0, "N-(r) must miss color 3!"
    pass4_36 = 0
    for a, b, c, d in pairs:
        P, Q = C4[a] | C4[b], C4[c] | C4[d]
        for sp in [(P, Q, C4[4]), (P, C4[4], Q), (C4[4], P, Q)]:
            if test_split_upgAB(out4, inn4, *sp):
                pass4_36 += 1
    C3r = C4[3] | C4[4]
    for a, b, c in [(0,1,2),(0,2,1),(1,2,0)]:
        parts = [C4[a] | C4[b], C4[c], C3r]
        for p0, p1, p2 in [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]:
            if test_split_upgAB(out4, inn4, parts[p0], parts[p1], parts[p2]):
                pass4_36 += 1
    assert pass4_36 == 0
    assert is_disj_pc(n4, out4, mask_from_set([2,7,18,24]), mask_from_set([0,4,8,13,15,17,19,20,21,23]))
    print(f"  [PASS] CE25_3col_Nminus_SC_ori_0of36 (n=25, ori, SC, N-(r) misses C3): Upgrade A+B = 0/36, Disj PC verified")

    # 5. CE27_BipAcycIS_SC_ori_0of6 (n=27, oriented, SC, Bipartite + Acyclic + IS)
    n5 = 27
    arcs5 = [
        (0,3),(0,4),(0,8),(0,9),(0,10),(0,15),(1,9),(1,10),(1,11),(1,16),(2,5),(2,17),
        (3,2),(3,10),(3,18),(4,2),(4,7),(4,11),(4,19),(5,1),(5,6),(5,10),(5,20),
        (6,0),(6,2),(6,3),(6,7),(6,8),(6,10),(6,11),(6,21),(7,0),(7,1),(7,3),(7,9),(7,11),(7,22),
        (8,2),(8,3),(8,5),(8,9),(8,10),(8,23),(9,2),(9,4),(9,5),(9,6),(9,24),
        (10,2),(10,4),(10,25),(11,8),(11,26),(12,3),(12,13),(13,14),(14,12),
        (15,14),(16,14),(17,14),(18,14),(19,14),(20,14),(21,13),(22,13),(23,13),(24,13),(25,13),(26,13)
    ]
    out5, inn5 = build_graph(n5, arcs5)
    assert is_source_free(n5, inn5) and is_sink_free(n5, out5) and is_strongly_connected(n5, out5, inn5)
    assert is_oriented(n5, out5, inn5)
    B0 = mask_from_set([0,1,2,12,21,22,23,24,25,26])
    B1 = mask_from_set([3,4,5,13])
    mB = B0 | B1
    Ac_order = [6,7,8,15,16,17,18,19,20,14]
    mAc = mask_from_set(Ac_order)
    mI = mask_from_set([9,10,11])
    assert (mB | mAc | mI) == (1 << n5) - 1 and (mB & mAc) == 0 and (mB & mI) == 0 and (mAc & mI) == 0
    # Verify B is bipartite (B0, B1 independent), Ac is acyclic (arcs follow Ac_order), I is independent!
    assert is_independent(B0, out5) and is_independent(B1, out5) and is_independent(mI, out5)
    pos = {v: i for i, v in enumerate(Ac_order)}
    for u, v in arcs5:
        if u in pos and v in pos:
            assert pos[u] < pos[v], f"Ac not acyclic: {u}->{v}"
    pass5_6 = 0
    for sp in [(mB,mAc,mI),(mAc,mB,mI),(mB,mI,mAc),(mAc,mI,mB),(mI,mB,mAc),(mI,mAc,mB)]:
        if test_split_upgAB(out5, inn5, *sp):
            pass5_6 += 1
    assert pass5_6 == 0
    assert is_disj_pc(n5, out5, mask_from_set([0,1,2,12,21,22]), mask_from_set([3,4,5,15,23,24,25,26]))
    print(f"  [PASS] CE27_BipAcycIS_SC_ori_0of6 (n=27, ori, SC, Bip+Acyc+IS): Upgrade A+B = 0/6, Disj PC verified")


# ---------------------------------------------------------------------------
# SUITE 3: Exact Rational Full FSQK LP on Base Witnesses & Min7 Minimal-QK Separation
# ---------------------------------------------------------------------------
def suite3_exact_lp_and_min7():
    print("\n=== SUITE 3: Exact Rational Full FSQK LP & n=7 Minimal-QK Separation ===")

    bases = [
        (
            "Base10_4col1_ori",
            10,
            [(0,1),(0,7),(1,3),(1,6),(1,7),(2,0),(2,4),(2,5),(3,4),(3,6),(3,8),
             (4,1),(4,9),(5,0),(5,3),(5,4),(5,8),(6,4),(6,5),(6,9),(7,2),(7,4),
             (7,6),(7,9),(8,1),(8,6),(9,1),(9,2),(9,3),(9,5),(9,8)],
        ),
        (
            "Base10_5col_ori",
            10,
            [(0,2),(0,3),(1,0),(1,2),(2,3),(2,4),(2,5),(2,9),(3,1),(3,7),(3,9),
             (4,1),(4,3),(4,6),(4,7),(5,4),(5,7),(6,5),(6,8),(7,6),(7,8),(7,9),
             (8,1),(8,2),(8,4),(8,5),(9,0),(9,1)],
        ),
        (
            "Base_3col_Nminus_0of36",
            11,
            [(0,6),(0,9),(1,4),(1,8),(2,0),(2,1),(2,3),(2,8),(2,9),(3,1),(3,4),(3,9),
             (4,2),(4,5),(4,6),(5,6),(6,9),(6,10),(7,0),(7,1),(7,5),(7,6),(7,8),
             (8,3),(8,5),(8,6),(8,9),(8,10),(9,4),(9,7),(9,10),(10,0),(10,2),(10,3),(10,4),(10,5),(10,7)],
        ),
        (
            "Base12_BipAcycIS_0of6_Thm32",
            12,
            [(0,3),(0,4),(0,8),(0,9),(0,10),(1,9),(1,10),(1,11),(2,5),(3,2),(3,10),
             (4,2),(4,7),(4,11),(5,1),(5,6),(5,10),(6,0),(6,2),(6,3),(6,7),(6,8),(6,10),(6,11),
             (7,0),(7,1),(7,3),(7,9),(7,11),(8,2),(8,3),(8,5),(8,9),(8,10),(9,2),(9,4),(9,5),(9,6),(10,2),(10,4),(11,8)],
        ),
    ]
    for name, n, arcs in bases:
        out, inn = build_graph(n, arcs)
        qks = enum_all_qks_bruteforce(n, out)
        t_star = exact_full_fsqk(n, qks)
        assert t_star <= Fraction(1, 2), f"Full FSQK > 1/2 on {name}!"
        print(f"  [PASS] {name} (n={n}): #QKs={len(qks)}, exact Full FSQK* = {t_star} ({float(t_star):.4f} <= 1/2)")

    # Min7_4col1_NoMinPC (n=7, SC oriented 4-col+1v)
    n7 = 7
    cols7 = [0,1,2,3,0,1,4]
    arcs7 = [(0,2),(0,3),(0,5),(1,3),(2,1),(3,6),(4,3),(5,2),(6,0),(6,2),(6,4)]
    out7, inn7 = build_graph(n7, arcs7)
    assert is_source_free(n7, inn7) and is_sink_free(n7, out7) and is_strongly_connected(n7, out7, inn7)
    assert is_oriented(n7, out7, inn7) and is_proper_coloring(n7, out7, cols7)
    all_qks7 = enum_all_qks_bruteforce(n7, out7)
    min_qks7 = [Q for Q in all_qks7 if not any((Q2 != Q and (Q2 & Q) == Q2) for Q2 in all_qks7)]
    min_pc = sum(
        1 for i in range(len(min_qks7)) for j in range(i + 1, len(min_qks7))
        if is_disj_pc(n7, out7, min_qks7[i], min_qks7[j])
    )
    all_pc = sum(
        1 for i in range(len(all_qks7)) for j in range(i + 1, len(all_qks7))
        if is_disj_pc(n7, out7, all_qks7[i], all_qks7[j])
    )
    assert len(min_qks7) == 3 and min_pc == 0
    assert is_disj_pc(n7, out7, mask_from_set([1,6]), mask_from_set([3,5]))
    t7 = exact_full_fsqk(n7, all_qks7)
    assert t7 == Fraction(1, 3)
    print(f"  [PASS] Min7_4col1_NoMinPC (n=7, ori, SC, 4-col+1v): #minQKs={len(min_qks7)} (DisjPC={min_pc}), #allQKs={len(all_qks7)} (DisjPC={all_pc}), exact Full FSQK* = {t7}")


if __name__ == "__main__":
    suite1_theorems()
    suite2_obstructions()
    suite3_exact_lp_and_min7()
    print("\nALL 3 SUITES PASSED (EXACT INTEGER / FRACTION VERIFICATION).")
