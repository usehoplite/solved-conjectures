#!/usr/bin/env python3
"""Exact Fraction verification suite for Lane: 3-Colorable & Simultaneous FSQK + WLQK."""

from fractions import Fraction
import random

# ---------- Digraph utilities ----------

def make_digraph(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        assert u != v
        out[u] |= 1 << v
        inn[v] |= 1 << u
    return n, out, inn

def is_source_free(n, inn):
    return all(inn[v] != 0 for v in range(n))

def nplus(out, S):
    res = 0
    m = S
    while m:
        lsb = m & -m
        res |= out[lsb.bit_length() - 1]
        m ^= lsb
    return res

def nplus_closed(out, S):
    return S | nplus(out, S)

def is_qk(n, out, S):
    if nplus(out, S) & S:
        return False
    d1 = nplus_closed(out, S)
    d2 = d1 | nplus(out, d1)
    return d2 == (1 << n) - 1

def enum_all_qks(n, out, inn, all_not_just_min=True):
    all_mask = (1 << n) - 1
    qks = []
    def ext(Q, avail):
        qks.append(Q)
        if not all_not_just_min:
            return
        cur = avail
        while cur:
            lsb = cur & -cur
            u = lsb.bit_length() - 1
            cur ^= lsb
            ext(Q | lsb, cur & ~(lsb | out[u] | inn[u]))
    def dfs(Q, dom1, avail):
        dom2 = dom1 | nplus(out, dom1)
        if dom2 == all_mask:
            ext(Q, avail)
            return
        uncov = all_mask & ~dom2
        best_cands = 0
        best_cnt = 10**9
        m = uncov
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            reach = lsb | inn[v]
            w = inn[v]
            while w:
                wlsb = w & -w
                reach |= inn[wlsb.bit_length() - 1]
                w ^= wlsb
            cands = reach & avail
            cnt = cands.bit_count()
            if cnt == 0:
                return
            if cnt < best_cnt:
                best_cnt = cnt
                best_cands = cands
                if cnt == 1:
                    break
        cur_avail = avail
        c = best_cands
        while c:
            lsb = c & -c
            u = lsb.bit_length() - 1
            c ^= lsb
            dfs(Q | lsb, dom1 | lsb | out[u], cur_avail & ~(lsb | out[u] | inn[u]))
            cur_avail ^= lsb
    dfs(0, 0, all_mask)
    return qks

def bip_kernel_max(out, X, Y):
    A, B = X, 0
    while True:
        newB = Y & ~nplus(out, A)
        newA = A & ~nplus(out, newB)
        if newA == A and newB == B:
            break
        A, B = newA, newB
    return A | B

def enum_all_kernels(out, inn, submask):
    """Enumerate all kernels of induced subdigraph on submask."""
    res = []
    def dfs(K, dom, avail):
        if dom == submask:
            res.append(K)
            return
        uncov = submask & ~dom
        best_cands = 0
        best_cnt = 10**9
        m = uncov
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            cands = (lsb | (inn[v] & submask)) & avail
            cnt = cands.bit_count()
            if cnt == 0:
                return
            if cnt < best_cnt:
                best_cnt = cnt
                best_cands = cands
                if cnt == 1:
                    break
        cur_avail = avail
        c = best_cands
        while c:
            lsb = c & -c
            u = lsb.bit_length() - 1
            c ^= lsb
            dfs(K | lsb, dom | lsb | (out[u] & submask),
                cur_avail & ~(lsb | out[u] | inn[u]))
            cur_avail ^= lsb
    dfs(0, 0, submask)
    return res

# ---------- Exact Rational Simplex for Zero-Sum Matrix Game ----------

def solve_game_exact(A):
    """
    Solve minimax value v = min_{y in Delta(m)} max_i (A y)_i = max_{x in Delta(R)} min_j (x^T A)_j
    for an R x m matrix A of Fractions with A_{ij} >= 0 (shifts by +1 if needed).
    Returns (v, x, y) all in exact Fraction!
    """
    R = len(A)
    m = len(A[0])
    min_entry = min(A[i][j] for i in range(R) for j in range(m))
    shift = Fraction(1) - min_entry if min_entry <= 0 else Fraction(0)
    B = [[A[i][j] + shift for j in range(m)] for i in range(R)]

    # Standard LP: maximize sum_{j=0}^{m-1} z_j subject to B z <= 1, z >= 0.
    # Optimal value is 1/(v + shift); dual variables give x / (v + shift).
    # Tableau: R rows (constraints), m + R + 1 cols (z_0..z_{m-1}, s_0..s_{R-1}, RHS).
    ncols = m + R
    tab = []
    for i in range(R):
        row = [B[i][j] for j in range(m)] + [Fraction(1 if k == i else 0) for k in range(R)] + [Fraction(1)]
        tab.append(row)
    # Objective row: -sum z_j (we minimize -sum z_j, i.e., pick most negative reduced cost)
    obj = [Fraction(-1) for _ in range(m)] + [Fraction(0) for _ in range(R)] + [Fraction(0)]
    tab.append(obj)
    basis = [m + i for i in range(R)]

    while True:
        # Bland's rule: first column with obj[c] < 0
        enter = -1
        for c in range(ncols):
            if tab[R][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(R):
            if tab[i][enter] > 0:
                ratio = tab[i][ncols] / tab[i][enter]
                if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [val / piv for val in tab[leave]]
        for i in range(R + 1):
            if i != leave and tab[i][enter] != 0:
                factor = tab[i][enter]
                tab[i] = [tab[i][c] - factor * tab[leave][c] for c in range(ncols + 1)]
        basis[leave] = enter

    opt_sum = tab[R][ncols]
    assert opt_sum > 0
    v_shifted = Fraction(1) / opt_sum
    v = v_shifted - shift

    z = [Fraction(0)] * m
    for i in range(R):
        if basis[i] < m:
            z[basis[i]] = tab[i][ncols]
    y = [val / opt_sum for val in z]
    x_raw = [tab[R][m + i] for i in range(R)]
    x = [val / opt_sum for val in x_raw]

    # Independent primal-dual verification!
    assert sum(y) == 1 and all(val >= 0 for val in y)
    assert sum(x) == 1 and all(val >= 0 for val in x)
    for i in range(R):
        assert sum(A[i][j] * y[j] for j in range(m)) <= v
    for j in range(m):
        assert sum(x[i] * A[i][j] for i in range(R)) >= v
    return v, x, y

# ---------- 1. Theorem 2: Simultaneous FSQK + WLQK for Semicomplete-plus-Sinks ----------

def verify_theorem2_semicomplete_plus_sinks():
    print("=== 1. Exact Constructive Verification of Theorem 2 (Simultaneous FSQK+WLQK for Semicomplete+Sinks) ===")
    rng = random.Random(2026)
    tested = 0
    for case in range(30):
        nt = 4 + (case % 4)  # 4..7
        ns = 2 + (case % 5)  # 2..6
        n = nt + ns
        arcs = []
        if case == 0:
            # Paley_7 + 5 sinks
            nt, ns, n = 7, 5, 12
            for i in range(7):
                for d in (1, 2, 4):
                    arcs.append((i, (i + d) % 7))
        elif case == 1:
            # Force a vertex 0 with NO strict in-neighbor in T (0->all, plus digon 0<->1)
            nt, ns, n = 5, 4, 9
            for j in range(1, nt):
                arcs.append((0, j))
            arcs.append((1, 0))
            for i in range(1, nt):
                for j in range(i + 1, nt):
                    if rng.random() < 0.5:
                        arcs.append((i, j))
                    else:
                        arcs.append((j, i))
        else:
            for i in range(nt):
                for j in range(i + 1, nt):
                    r = rng.random()
                    if r < 0.2:
                        arcs.append((i, j)); arcs.append((j, i))
                    elif r < 0.6:
                        arcs.append((i, j))
                    else:
                        arcs.append((j, i))
        # Ensure T is source-free
        n_tmp, out_t, inn_t = make_digraph(nt, arcs)
        for v in range(nt):
            if inn_t[v] == 0:
                u = (v + 1) % nt
                arcs.append((u, v))
        # Add arcs from T to S (each sink has >=1 in-neighbor in T)
        for s in range(nt, n):
            u = rng.randrange(nt)
            arcs.append((u, s))
            for t in range(nt):
                if t != u and rng.random() < 0.3:
                    arcs.append((t, s))
        n, out, inn = make_digraph(n, arcs)
        assert is_source_free(n, inn)

        # Construct distribution pi on T (either 2-vertex digon pair if some w has no strict in-neighbor, else Bipartisan Set!)
        no_strict_in = None
        for v in range(nt):
            has_strict = any(((inn[v] >> u) & 1) and not ((out[v] >> u) & 1) for u in range(nt))
            if not has_strict:
                no_strict_in = v
                break
        if no_strict_in is not None:
            v = no_strict_in
            u = next(x for x in range(nt) if (inn[v] >> x) & 1)
            pi = [Fraction(0)] * nt
            pi[v] = Fraction(1, 2)
            pi[u] = Fraction(1, 2)
        else:
            # Solve skew-symmetric Bipartisan Set game M_{t,v}
            M = []
            for t in range(nt):
                row = []
                for v in range(nt):
                    if t == v:
                        row.append(Fraction(0))
                    else:
                        tv = (out[t] >> v) & 1
                        vt = (out[v] >> t) & 1
                        if tv and not vt:
                            row.append(Fraction(1))
                        elif vt and not tv:
                            row.append(Fraction(-1))
                        else:
                            row.append(Fraction(0))
                M.append(row)
            # We want pi in Delta(T) with sum_t pi_t M_{t,v} >= 0 for all v
            # In solve_game_exact(M): x satisfies sum_t x_t M_{t,v} >= v_game = 0!
            v_game, pi, _ = solve_game_exact(M)
            assert v_game == 0

        # Verify pi_v <= 1/2, Pr[v in N+_T[t]] >= 1/2, and every t in supp(pi) is a king of T
        T_mask = (1 << nt) - 1
        for t in range(nt):
            if pi[t] > 0:
                d1 = (1 << t) | (out[t] & T_mask)
                d2 = d1 | (nplus(out, d1) & T_mask)
                assert d2 == T_mask, "Support vertex is not a king of T!"
        for v in range(nt):
            assert pi[v] <= Fraction(1, 2)
            prob_dom = sum(pi[t] for t in range(nt) if t == v or ((out[t] >> v) & 1))
            assert prob_dom >= Fraction(1, 2)

        # Now verify sink coin-flip construction on S:
        # For each s in S: A_s = {t in T: t->s}, B_s = {t in T\A_s: s in N++(t)}, C_s = T \ (A_s u B_s)
        for s in range(nt, n):
            pA = sum(pi[t] for t in range(nt) if (out[t] >> s) & 1)
            pB = Fraction(0)
            pC = Fraction(0)
            for t in range(nt):
                if (out[t] >> s) & 1:
                    continue
                if nplus(out, out[t] & T_mask) & (1 << s):
                    pB += pi[t]
                else:
                    pC += pi[t]
            assert pA + pB + pC == 1
            assert pC <= Fraction(1, 2)
            p_s = Fraction(0) if pB <= Fraction(1, 2) else (pB - Fraction(1, 2)) / pB
            assert 0 <= p_s <= 1
            pr_in_Q = pC + p_s * pB
            pr_in_not_dom = (1 - p_s) * pB
            assert pr_in_Q <= Fraction(1, 2)
            assert pr_in_not_dom <= Fraction(1, 2)
            # Also verify that for every t in supp(pi), both choices in B_s yield valid QKs of H!
            for t in range(nt):
                if pi[t] > 0:
                    base_Q = (1 << t)
                    for s2 in range(nt, n):
                        if not ((out[t] >> s2) & 1) and not (nplus(out, out[t] & T_mask) & (1 << s2)):
                            base_Q |= (1 << s2)
                    assert is_qk(n, out, base_Q)
                    if (not ((out[t] >> s) & 1)) and (nplus(out, out[t] & T_mask) & (1 << s)):
                        assert is_qk(n, out, base_Q | (1 << s))
        tested += 1
    print(f"  [VERIFIED] All {tested} source-free Semicomplete+Sinks digraphs satisfy exact val_FSQK(H+) <= 1/2 (Simultaneous FSQK+WLQK)!")

# ---------- 2. Exact Refutation of Quadratic Strengthening ----------

def verify_quadratic_refutation():
    print("\n=== 2. Exact Refutation of Quadratic Strengthening of Simultaneous FSQK+WLQK ===")
    # 4-vertex source-free digraph (with 1 digon)
    H4 = make_digraph(4, [(0,1), (1,0), (0,2), (1,2), (2,3)])
    # 5-vertex ORIENTED source-free digraph
    H5 = make_digraph(5, [(0,1), (1,2), (2,0), (0,3), (1,3), (2,3), (3,4)])
    for name, (n, out, inn), sink in [("H4 (digon+path, n=4)", H4, 3), ("H5 (oriented C3+path, n=5)", H5, 4)]:
        assert is_source_free(n, inn)
        qks = enum_all_qks(n, out, inn, all_not_just_min=True)
        f = [Fraction(1, 2) if v == sink else Fraction(0) for v in range(n)]
        g = [Fraction(1, 2) if v == sink else Fraction(0) for v in range(n)]
        vals = []
        for S in qks:
            dom = nplus_closed(out, S)
            val = sum(g[v] for v in range(n) if (dom >> v) & 1) - sum(f[v] for v in range(n) if (S >> v) & 1)
            vals.append(val)
        rhs = (sum(g) - sum(f)) / 2
        assert max(vals) == rhs == Fraction(0)
        quad1 = sum(f) * sum(g)
        quad2 = sum(f[v] * g[v] for v in range(n))
        assert quad1 == Fraction(1, 4) and quad2 == Fraction(1, 4)
        print(f"  [VERIFIED] {name}: |Q(H)|={len(qks)}, max_S(g(N+[S])-f(S)) = {max(vals)} == (g(V)-f(V))/2 = {rhs}, "
              f"while f(V)g(V)={quad1}, sum f_v g_v={quad2}")

# ---------- 3. Exact Analysis of 9-Vertex Oriented 3-Colorable Digraph ----------

def verify_3col_n9():
    print("\n=== 3. Exact Analysis of 9-Vertex Oriented 3-Colorable Source-Free Digraph ===")
    arcs = [
        (0,1), (1,2), (1,6), (2,3), (3,1), (3,5), (3,7), (3,8),
        (4,2), (4,3), (5,1), (5,4), (6,5), (6,7), (7,5), (8,0)
    ]
    col = [i % 3 for i in range(9)]
    for u, v in arcs:
        assert col[u] != col[v]
        assert (v, u) not in arcs  # oriented!
    n, out, inn = make_digraph(9, arcs)
    assert is_source_free(n, inn)
    cmask = [0, 0, 0]
    for i in range(9):
        cmask[col[i]] |= (1 << i)
    all_mask = (1 << 9) - 1

    # F1 (6 extremal kernels of D - C_k), F2 (6 extremal lifted QKs of D - N^+[C_i])
    F1, F2 = set(), set()
    F1_all, F2_all = set(), set()
    for i in range(3):
        for j in range(3):
            if i == j: continue
            F1.add(bip_kernel_max(out, cmask[i], cmask[j]))
            rem = all_mask & ~nplus_closed(out, cmask[i])
            k = 3 - i - j
            K = bip_kernel_max(out, rem & cmask[j], rem & cmask[k])
            F2.add(K | (cmask[i] & ~nplus(out, K)))
        # ALL kernels of D - C_i
        for K in enum_all_kernels(out, inn, all_mask & ~cmask[i]):
            assert is_qk(n, out, K)
            F1_all.add(K)
        # ALL kernels of D - N^+[C_i]
        rem = all_mask & ~nplus_closed(out, cmask[i])
        for K in enum_all_kernels(out, inn, rem):
            q = K | (cmask[i] & ~nplus(out, K))
            assert is_qk(n, out, q)
            F2_all.add(q)

    F12 = sorted(F1 | F2)
    F12_all = sorted(F1_all | F2_all)
    all_qks = sorted(set(enum_all_qks(n, out, inn, all_not_just_min=False)))

    def count_disj(qs):
        return sum(1 for a in range(len(qs)) for b in range(a + 1, len(qs)) if (qs[a] & qs[b]) == 0)

    def val_fsqk_family(qs):
        A = [[Fraction(1 if (q >> v) & 1 else 0) for q in qs] for v in range(n)]
        v, x, y = solve_game_exact(A)
        return v

    v_F12 = val_fsqk_family(F12)
    v_F12_all = val_fsqk_family(F12_all)
    v_full = val_fsqk_family(all_qks)
    print(f"  [VERIFIED] 9-vertex oriented 3-col sf digraph:")
    print(f"    F1 u F2 (extremal, |F|={len(F12)}): disjPairs={count_disj(F12)}, exact val_FSQK = {v_F12}")
    print(f"    F1_all u F2_all (all bip kernels, |F|={len(F12_all)}): disjPairs={count_disj(F12_all)}, exact val_FSQK = {v_F12_all}")
    print(f"    Full minQ(D) (|minQ|={len(all_qks)}): disjPairs={count_disj(all_qks)}, exact val_FSQK = {v_full}")
    assert count_disj(F12) == 0 and count_disj(all_qks) > 0 and v_full <= Fraction(1, 2)

# ---------- 4. Exact Certificates for Named H+ Digraphs ----------

def verify_named_H_plus():
    print("\n=== 4. Exact Fraction Primal-Dual Certificates for Named H+ Digraphs ===")
    named = [
        ("C7(1,2)+",     7,  [1, 2]),
        ("Paley_7+",     7,  [1, 2, 4]),
        ("C9(1,4)+",     9,  [1, 4]),
        ("C11(1,3,4,5)+",11, [1, 3, 4, 5]),
        ("Paley_11+",    11, [1, 3, 4, 5, 9]),
    ]
    for name, n, jumps in named:
        arcs = [(i, (i + d) % n) for i in range(n) for d in jumps]
        n, out, inn = make_digraph(n, arcs)
        qks = enum_all_qks(n, out, inn, all_not_just_min=True)
        all_mask = (1 << n) - 1
        # Rows: 0..n-1 (v in S), n..2n-1 (v not in N+[S])
        A = []
        for v in range(n):
            A.append([Fraction(1 if (S >> v) & 1 else 0) for S in qks])
        for v in range(n):
            A.append([Fraction(1 if not ((nplus_closed(out, S) >> v) & 1) else 0) for S in qks])
        val, x, y = solve_game_exact(A)
        disj = sum(1 for i in range(len(qks)) for j in range(i + 1, len(qks))
                   if (qks[i] & qks[j]) == 0 and (nplus_closed(out, qks[i]) | nplus_closed(out, qks[j])) == all_mask)
        assert val <= Fraction(1, 2)
        print(f"  [VERIFIED] {name:14s} n_H={n:2d} |Q(H)|={len(qks):3d} disj(H+)={disj:3d} exact val_FSQK(H+) = {val}")

# ---------- 5. Theorem 1: Constructive Check of WLQK >= 1/2 on 4-Colorable Digraphs ----------

def verify_theorem1_4col_wlqk():
    print("\n=== 5. Exact Fraction Verification of Theorem 1 (WLQK >= 1/2 on 4-Colorable Digraphs) ===")
    rng = random.Random(777)
    for t in range(25):
        n = 8 + (t % 3)
        col = [i % 4 for i in range(n)]
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                if col[i] == col[j]: continue
                if rng.random() < 0.55:
                    if rng.random() < 0.5: arcs.append((i, j))
                    else: arcs.append((j, i))
        n, out, inn = make_digraph(n, arcs)
        for v in range(n):
            if inn[v] == 0:
                u = next(x for x in range(n) if col[x] != col[v])
                arcs.append((u, v))
        n, out, inn = make_digraph(n, arcs)
        qks = enum_all_qks(n, out, inn, all_not_just_min=True)
        # val_WLQK(H) = 1 - min_mu max_v Pr[v not in N+[S]]
        A = [[Fraction(1 if not ((nplus_closed(out, S) >> v) & 1) else 0) for S in qks] for v in range(n)]
        val_miss, _, _ = solve_game_exact(A)
        assert Fraction(1) - val_miss >= Fraction(1, 2)
    print("  [VERIFIED] All 25 random 4-colorable source-free digraphs satisfy exact val_WLQK(H) >= 1/2!")

if __name__ == "__main__":
    verify_theorem2_semicomplete_plus_sinks()
    verify_quadratic_refutation()
    verify_3col_n9()
    verify_named_H_plus()
    verify_theorem1_4col_wlqk()
    print("\nALL EXACT-RATIONAL VERIFICATIONS PASSED.")
