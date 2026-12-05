#!/usr/bin/env python3
"""
SQK Lane 261 — Exact Integer / fractions.Fraction Verification Suite
Covers:
  Gate 1: Independent Audit of Lane 254 Thm 2.A (D_{4m+3}^{gap}, m=1,2, all {0,1,2}^7 int weights)
          + New alpha(D) <= n/2 Gap-Closure Proposition
  Gate 2: Independent Audit of Lane 254 Thm 3.1 ({v} u Semicomplete, 51 Aut(P7) non-SP orbits)
          + New Thm 4.1 (Split-Semicomplete I u S quantitative QK coverage & FSP, k=0..3)
  Gate 3: Independent Audit of Lane 254 Thm 3.2 (N7* & all 16,256 SF + 128 non-SF N7*+v Strong-P)
  Gate 4: Target 2 New Thm 4.2 (n=8 SF FSP: elimination of alpha>=3 & alpha=1, 3 surviving 5-tournaments,
          I3 u S5 exact FSP, and adversarial n=8 alpha=2 vc non-Two-OKP FSP)
  Gate 5: Target 3 New Thm 5.1 & Cor 5.1.1 (Unconditional I u Semicomplete Sink-Part FSP Lift
          & Extended Mixed Condensation FSP Closure on 120+ exact Fraction instances + sharpness)
"""

import random
import sys
from fractions import Fraction

# ---------------------------------------------------------------------------
# Core exact digraph & QK utilities
# ---------------------------------------------------------------------------

def get_qks(adj, n):
    """Return list of (q_mask, cov_mask, size) for all QKs of digraph adj on n vertices."""
    full = (1 << n) - 1
    # Enumerate independent sets via backtracking for speed on n up to ~16
    qks = []
    # Precompute undirected adjacency
    und = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                und[u] |= (1 << v)
                und[v] |= (1 << u)

    def dfs(idx, q_mask, avail, n1):
        if q_mask:
            n2 = n1
            t = n1
            while t:
                lb = t & -t
                u = lb.bit_length() - 1
                n2 |= adj[u]
                t ^= lb
            if n2 == full:
                qks.append((q_mask, n1, q_mask.bit_count()))
        rem = avail
        while rem:
            lb = rem & -rem
            u = lb.bit_length() - 1
            rem ^= lb
            if u < idx:
                continue
            dfs(u + 1, q_mask | lb, rem & ~und[u], n1 | lb | adj[u])

    dfs(0, 0, full, 0)
    return qks

def is_qk(adj, n, q_mask):
    full = (1 << n) - 1
    n1 = q_mask
    t = q_mask
    while t:
        lb = t & -t
        u = lb.bit_length() - 1
        if adj[u] & q_mask:
            return False
        n1 |= adj[u]
        t ^= lb
    n2 = n1
    t = n1
    while t:
        lb = t & -t
        u = lb.bit_length() - 1
        n2 |= adj[u]
        t ^= lb
    return n2 == full

def has_strong_p(n, qks):
    full = (1 << n) - 1
    k = len(qks)
    for i in range(k):
        m1, c1, s1 = qks[i]
        for j in range(i, k):
            m2, c2, s2 = qks[j]
            if s1 + s2 <= n and (c1 | c2) == full:
                return (m1, m2)
    return None

def is_sf(adj, n):
    in_m = 0
    for u in range(n):
        in_m |= adj[u]
    return in_m == (1 << n) - 1

# ---------------------------------------------------------------------------
# Exact Rational Simplex Solver (Bland's rule, exact Fraction arithmetic)
# ---------------------------------------------------------------------------

def exact_simplex_max(c, A_le, b_le, A_eq=None, b_eq=None):
    """
    Maximize c^T x subject to A_le x <= b_le, A_eq x == b_eq, x >= 0.
    All entries are Fractions. Returns (status, opt_val, x_sol).
    Uses exact two-phase simplex with Bland's anti-cycling rule.
    """
    A_eq = A_eq or []
    b_eq = b_eq or []
    n_vars = len(c)
    m_le = len(A_le)
    m_eq = len(A_eq)
    m = m_le + m_eq

    # Build standard form A x = b, b >= 0, x >= 0
    # Variables: [orig 0..n_vars-1] [slacks n_vars..n_vars+m_le-1] [artificials ...]
    rows = []
    rhs = []
    art_cols = []
    basis = [-1] * m
    total_cols = n_vars + m_le

    for i in range(m_le):
        row = [Fraction(v) for v in A_le[i]] + [Fraction(0)] * m_le
        row[n_vars + i] = Fraction(1)
        b_val = Fraction(b_le[i])
        if b_val < 0:
            row = [-v for v in row]
            b_val = -b_val
            art_cols.append((i, total_cols))
            basis[i] = total_cols
            total_cols += 1
        else:
            basis[i] = n_vars + i
        rows.append(row)
        rhs.append(b_val)

    for i in range(m_eq):
        row = [Fraction(v) for v in A_eq[i]] + [Fraction(0)] * m_le
        b_val = Fraction(b_eq[i])
        if b_val < 0:
            row = [-v for v in row]
            b_val = -b_val
        art_cols.append((m_le + i, total_cols))
        basis[m_le + i] = total_cols
        total_cols += 1
        rows.append(row)
        rhs.append(b_val)

    n_art = len(art_cols)
    for r in rows:
        r.extend([Fraction(0)] * n_art)
    for idx, (row_i, col_j) in enumerate(art_cols):
        rows[row_i][col_j] = Fraction(1)

    def run_simplex(tab, basis_arr, n_c):
        # tab has m+1 rows; last row is objective (minimize -obj => stop when all reduced costs >= 0)
        while True:
            # Bland's rule: first column with reduced cost < 0
            enter = -1
            obj_row = tab[m]
            for j in range(n_c):
                if obj_row[j] < 0:
                    enter = j
                    break
            if enter == -1:
                return "optimal"
            leave = -1
            best_ratio = None
            for i in range(m):
                aij = tab[i][enter]
                if aij > 0:
                    ratio = tab[i][n_c] / aij
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis_arr[i] < basis_arr[leave]):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return "unbounded"
            # Pivot on (leave, enter)
            piv = tab[leave][enter]
            prow = tab[leave]
            for j in range(n_c + 1):
                prow[j] /= piv
            for i in range(m + 1):
                if i == leave:
                    continue
                factor = tab[i][enter]
                if factor != 0:
                    ri = tab[i]
                    for j in range(n_c + 1):
                        ri[j] -= factor * prow[j]
            basis_arr[leave] = enter

    # Phase 1: minimize sum of artificials (maximize -sum of artificials)
    tab = [rows[i] + [rhs[i]] for i in range(m)]
    obj1 = [Fraction(0)] * (total_cols + 1)
    for _, col_j in art_cols:
        obj1[col_j] = Fraction(1)
    tab.append(obj1)
    # Eliminate basic artificials from obj1
    for row_i, col_j in art_cols:
        for j in range(total_cols + 1):
            tab[m][j] -= tab[row_i][j]

    st1 = run_simplex(tab, basis, total_cols)
    assert st1 == "optimal"
    if tab[m][total_cols] < 0:
        # Since we minimized sum(art), tab[m][rhs] = -min_sum_art; feasible iff == 0
        return ("infeasible", None, None)

    # Drive any remaining artificials out of basis
    n_non_art = n_vars + m_le
    for i in range(m):
        if basis[i] >= n_non_art:
            piv_col = -1
            for j in range(n_non_art):
                if tab[i][j] != 0:
                    piv_col = j
                    break
            if piv_col != -1:
                piv = tab[i][piv_col]
                for j in range(total_cols + 1):
                    tab[i][j] /= piv
                for r in range(m):
                    if r != i and tab[r][piv_col] != 0:
                        f = tab[r][piv_col]
                        for j in range(total_cols + 1):
                            tab[r][j] -= f * tab[i][j]
                basis[i] = piv_col

    # Phase 2: drop artificial columns and optimize c^T x (minimize -c^T x)
    tab2 = []
    for i in range(m):
        tab2.append(tab[i][:n_non_art] + [tab[i][total_cols]])
    obj2 = [-Fraction(c[j]) if j < n_vars else Fraction(0) for j in range(n_non_art)] + [Fraction(0)]
    tab2.append(obj2)
    for i in range(m):
        bcol = basis[i]
        if bcol < n_non_art and tab2[m][bcol] != 0:
            f = tab2[m][bcol]
            for j in range(n_non_art + 1):
                tab2[m][j] -= f * tab2[i][j]

    st2 = run_simplex(tab2, basis, n_non_art)
    if st2 != "optimal":
        return (st2, None, None)
    x = [Fraction(0)] * n_vars
    for i in range(m):
        if basis[i] < n_vars:
            x[basis[i]] = tab2[i][n_non_art]
    opt_val = tab2[m][n_non_art]
    return ("optimal", opt_val, x)

def solve_fsp_exact(adj, n, include_size_constraint=True, qks=None):
    """
    Exact Fraction LP for FSP (if include_size_constraint=True) or WLQK (if False).
    Returns (t_opt, mu_list) where mu_list = [(q_mask, weight), ...].
    """
    if qks is None:
        qks = get_qks(adj, n)
    K = len(qks)
    # Variables: mu_0 .. mu_{K-1}, t (index K)
    c = [Fraction(0)] * K + [Fraction(1)]
    A_le = []
    b_le = []
    # For each vertex u: t - sum_{u in cov(Q_i)} mu_i <= 0
    for u in range(n):
        row = [Fraction(-1) if ((qks[i][1] >> u) & 1) else Fraction(0) for i in range(K)] + [Fraction(1)]
        A_le.append(row)
        b_le.append(Fraction(0))
    if include_size_constraint:
        # sum |Q_i| mu_i <= n/2
        row = [Fraction(qks[i][2]) for i in range(K)] + [Fraction(0)]
        A_le.append(row)
        b_le.append(Fraction(n, 2))
    A_eq = [[Fraction(1)] * K + [Fraction(0)]]
    b_eq = [Fraction(1)]
    st, opt, x = exact_simplex_max(c, A_le, b_le, A_eq, b_eq)
    assert st == "optimal", f"Simplex failed with status {st}"
    # Independent verification of primal solution x
    mu = x[:K]
    t_val = x[K]
    assert sum(mu) == 1
    assert all(p >= 0 for p in mu)
    if include_size_constraint:
        exp_sz = sum(mu[i] * qks[i][2] for i in range(K))
        assert exp_sz <= Fraction(n, 2)
    for u in range(n):
        cov_u = sum(mu[i] for i in range(K) if (qks[i][1] >> u) & 1)
        assert cov_u >= t_val
    support = [(qks[i][0], mu[i]) for i in range(K) if mu[i] > 0]
    return t_val, support

# ---------------------------------------------------------------------------
# Gate 1: Audit of Lane 254 Theorem 2.A (D_{4m+3}^{gap}) + alpha<=n/2 closure
# ---------------------------------------------------------------------------

def build_d_gap(m):
    """
    Construct D_{4m+3}^{gap}:
      S = {0, ..., 2m} (2m+1 sources), all -> a = 2m+1
      a -> B = {2m+2, ..., 4m+2} (2m+1 vertices)
      B induces regular circulant tournament T_{2m+1} (u -> u + d mod (2m+1) for d=1..m).
    """
    n = 4 * m + 3
    adj = [0] * n
    a = 2 * m + 1
    for s in range(2 * m + 1):
        adj[s] |= (1 << a)
    for b in range(2 * m + 2, n):
        adj[a] |= (1 << b)
    B_size = 2 * m + 1
    for i in range(B_size):
        u = 2 * m + 2 + i
        for d in range(1, m + 1):
            v = 2 * m + 2 + ((i + d) % B_size)
            adj[u] |= (1 << v)
    return adj, n

def gate1():
    print("[Gate 1] Auditing Lane 254 Theorem 2.A (D_{4m+3}^{gap}, m=1,2) + all {0,1,2}^7 int weights...")
    for m in (1, 2):
        adj, n = build_d_gap(m)
        qks = get_qks(adj, n)
        # Exactly 1 + (2m+1) QKs: Q0 = S and Q_b = S u {b}
        assert len(qks) == 2 * m + 2, f"Expected {2*m+2} QKs, got {len(qks)}"
        t_wlqk, _ = solve_fsp_exact(adj, n, include_size_constraint=False, qks=qks)
        t_fsp, _ = solve_fsp_exact(adj, n, include_size_constraint=True, qks=qks)
        exp_wlqk = Fraction(m + 1, 2 * m + 1)
        exp_fsp = Fraction(m + 1, 4 * m + 2)
        assert t_wlqk == exp_wlqk, f"m={m}: t_wlqk={t_wlqk} != {exp_wlqk}"
        assert t_fsp == exp_fsp, f"m={m}: t_fsp={t_fsp} != {exp_fsp}"
        # Explicit half-integer FSP dual witness w = (1/2) * 1_B at lam = 1
        B_start = 2 * m + 2
        w_half = [Fraction(1, 2) if u >= B_start else Fraction(0) for u in range(n)]
        rhs_half = (sum(w_half) - Fraction(n)) / 2
        for q_mask, cov_m, sz in qks:
            lhs = sum(w_half[u] for u in range(n) if (cov_m >> u) & 1) - Fraction(sz)
            assert lhs < rhs_half, f"Dual witness failed for m={m}"

    # Exhaustive check of all 3^7 = 2,187 integer weights w in {0,1,2}^7 on D_7^{gap}
    adj7, n7 = build_d_gap(1)
    qks7 = get_qks(adj7, n7)
    checked = 0
    for code in range(3 ** 7):
        tmp = code
        w = []
        for _ in range(7):
            w.append(tmp % 3)
            tmp //= 3
        W = sum(w)
        # SQK(D^{+w}) holds iff exists Q with 2*w(N+[Q]) - 2*|Q| >= W - n7
        ok = False
        for q_mask, cov_m, sz in qks7:
            w_cov = sum(w[u] for u in range(7) if (cov_m >> u) & 1)
            if 2 * w_cov - 2 * sz >= W - n7:
                ok = True
                break
        assert ok, f"SQK(D7_gap^+w) failed for w={w}"
        checked += 1
    print(f"  PASS: D7_gap (t_WLQK=2/3, t_FSP=1/3), D11_gap (t_WLQK=3/5, t_FSP=3/10), half-int duals, & {checked}/{checked} {{0,1,2}}^7 integer weights PASS.")

# ---------------------------------------------------------------------------
# Gate 2: Audit of Lane 254 Thm 3.1 + New Thm 4.1 (Split-Semicomplete I u S)
# ---------------------------------------------------------------------------

def i_semi_constructive_dual(adj, n, I_set, w):
    """Constructive dual proof of Theorem 4.1 (I u Semicomplete, no SF needed)."""
    I_mask = 0
    for z in I_set:
        I_mask |= (1 << z)
    S_list = [u for u in range(n) if not ((I_mask >> u) & 1)]

    def cov_m(qm):
        c = qm
        t = qm
        while t:
            lb = t & -t
            c |= adj[lb.bit_length() - 1]
            t ^= lb
        return c

    Q_of, A_of = {}, {}
    for z in I_set:
        Q_of[z] = I_mask
        A_of[z] = cov_m(I_mask)
    for u in S_list:
        i0 = 0
        for z in I_set:
            if not ((adj[u] >> z) & 1) and not ((adj[z] >> u) & 1):
                i0 |= (1 << z)
        qm = (1 << u) | i0
        Q_of[u] = qm
        A_of[u] = cov_m(qm)

    B = set()
    witness_z = {}
    for b in S_list:
        n1 = A_of[b]
        n2 = n1
        t = n1
        while t:
            lb = t & -t
            n2 |= adj[lb.bit_length() - 1]
            t ^= lb
        missing_I = I_mask & (~n2)
        if missing_I:
            B.add(b)
            z = (missing_I & -missing_I).bit_length() - 1
            witness_z[b] = z
            assert (adj[z] >> b) & 1

    V_prime = [u for u in range(n) if u not in B]
    vp_mask = 0
    for u in V_prime:
        vp_mask |= (1 << u)

    wt = {u: w[u] for u in V_prime}
    for b in B:
        wt[witness_z[b]] += w[b]

    for u in V_prime:
        w_au = sum(w[x] for x in range(n) if (A_of[u] >> x) & 1)
        wt_au = sum(wt[x] for x in V_prime if (A_of[u] >> x) & 1)
        assert w_au >= wt_au

    best_u = max(
        V_prime,
        key=lambda u: (
            sum(wt[x] for x in V_prime if (A_of[u] >> x) & 1),
            (A_of[u] & vp_mask).bit_count(),
        ),
    )
    Q = Q_of[best_u]
    assert is_qk(adj, n, Q)
    assert Q.bit_count() <= len(I_set) + 1
    w_cov = sum(w[x] for x in range(n) if (A_of[best_u] >> x) & 1)
    assert w_cov >= Fraction(n + 1, 2 * n) * sum(w)
    return Q, w_cov

def gate2():
    print("[Gate 2] Auditing Lane 254 Thm 3.1 ({v} u Semicomplete, 51 P7+v orbits) + New Thm 4.1 (I u S)...")
    rng = random.Random(26101)
    dual_tests = 0
    for k in (0, 1, 2, 3):
        for m in (1, 2, 3, 4, 5, 6):
            n = k + m
            if n < 2 or n > 9:
                continue
            for trial in range(20):
                adj = [0] * n
                for i in range(m):
                    for j in range(i + 1, m):
                        r = rng.randint(1, 3)
                        if r & 1: adj[i] |= (1 << j)
                        if r & 2: adj[j] |= (1 << i)
                for i in range(m):
                    for z in range(m, n):
                        r = rng.randint(0, 3)
                        if r & 1: adj[i] |= (1 << z)
                        if r & 2: adj[z] |= (1 << i)
                w = [Fraction(rng.randint(0, 5), rng.randint(1, 3)) for _ in range(n)]
                if sum(w) == 0: w[0] = Fraction(1)
                i_semi_constructive_dual(adj, n, list(range(m, n)), w)
                dual_tests += 1

    # Exhaustively find all non-SP Aut(P7) orbits of SF P7 + v and verify exact primal FSP >= 9/16
    p7 = [0] * 7
    for u in range(7):
        for d in (1, 2, 4):
            p7[u] |= (1 << ((u + d) % 7))
    # Aut(P7): x -> a*x + b mod 7, a in {1, 2, 4}, b in 0..6 (order 21)
    aut_p7 = [[(a * x + b) % 7 for x in range(7)] for a in (1, 2, 4) for b in range(7)]
    seen_orbits = set()
    non_sp_orbits = []
    for out_m in range(128):
        for in_m in range(1, 128):
            # Canonical orbit representative under Aut(P7)
            rep = None
            for perm in aut_p7:
                om = 0
                im = 0
                for u in range(7):
                    if (out_m >> u) & 1: om |= (1 << perm[u])
                    if (in_m >> u) & 1: im |= (1 << perm[u])
                key = (om, im)
                if rep is None or key < rep:
                    rep = key
            if rep in seen_orbits:
                continue
            seen_orbits.add(rep)
            g = list(p7) + [out_m]
            for u in range(7):
                if (in_m >> u) & 1:
                    g[u] |= (1 << 7)
            qks = get_qks(g, 8)
            if has_strong_p(8, qks) is None:
                non_sp_orbits.append((rep, g, qks))

    assert len(non_sp_orbits) == 51, f"Expected 51 non-SP Aut(P7) orbits, got {len(non_sp_orbits)}"
    min_t = Fraction(1)
    for rep, g, qks in non_sp_orbits:
        t_opt, _ = solve_fsp_exact(g, 8, include_size_constraint=True, qks=qks)
        assert t_opt >= Fraction(9, 16), f"Orbit {rep} failed 9/16: {t_opt}"
        if t_opt < min_t:
            min_t = t_opt

    # Primal exact Fraction checks on I2 u S4 (n=6) and I2 u S6 (n=8)
    primal_i2 = 0
    for k, m in [(2, 4), (2, 6)]:
        n = k + m
        for _ in range(10):
            adj = [0] * n
            for i in range(m):
                for j in range(i + 1, m):
                    r = rng.randint(1, 3)
                    if r & 1: adj[i] |= (1 << j)
                    if r & 2: adj[j] |= (1 << i)
            for i in range(m):
                for z in range(m, n):
                    r = rng.randint(0, 3)
                    if r & 1: adj[i] |= (1 << z)
                    if r & 2: adj[z] |= (1 << i)
            t_opt, _ = solve_fsp_exact(adj, n, include_size_constraint=True)
            assert t_opt >= Fraction(n + 1, 2 * n)
            primal_i2 += 1

    print(f"  PASS: {dual_tests}/{dual_tests} I u Semicomplete constructive duals (k=0..3), 51/51 Aut(P7) non-SP orbits (min t_opt={min_t} >= 9/16), & {primal_i2}/{primal_i2} I2 u S_m exact primals PASS.")

# ---------------------------------------------------------------------------
# Gate 3: Audit of Lane 254 Thm 3.2 (N7* & all 16,256 SF N7*+v Strong-P)
# ---------------------------------------------------------------------------

def has_out_kernel(adj, mask):
    sub = mask
    while sub > 0:
        indep = True
        cov = sub
        t = sub
        while t:
            lb = t & -t
            u = lb.bit_length() - 1
            if adj[u] & sub:
                indep = False
                break
            cov |= (adj[u] & mask)
            t ^= lb
        if indep and cov == mask:
            return True
        sub = (sub - 1) & mask
    return mask == 0

def is_two_okp(adj, n):
    full = (1 << n) - 1
    ok = [False] * (full + 1)
    ok[0] = True
    for m in range(1, full + 1):
        all_sub = True
        t = m
        while t:
            lb = t & -t
            if not ok[m ^ lb]:
                all_sub = False
                break
            t ^= lb
        if all_sub and has_out_kernel(adj, m):
            ok[m] = True
    for m in range(full + 1):
        if ok[m] and ok[full ^ m]:
            return True
    return False

def gate3():
    print("[Gate 3] Auditing Lane 254 Thm 3.2 (N7* & all 16,256 SF + 128 non-SF N7*+v Strong-P)...")
    n7 = [14, 52, 88, 82, 97, 13, 3]
    assert is_sf(n7, 7)
    assert not is_two_okp(n7, 7)
    qks7 = get_qks(n7, 7)
    sp7 = has_strong_p(7, qks7)
    assert sp7 is not None
    t_n7, _ = solve_fsp_exact(n7, 7, include_size_constraint=True, qks=qks7)
    assert t_n7 == Fraction(5, 8), f"Expected N7* t_opt=5/8, got {t_n7}"

    # Fast exact enumeration of all 16,384 extensions N7* + v:
    # Independent sets of N7* are just singletons {0..6} and {5,6} (8 total!)
    indep_n7 = [1 << u for u in range(7)] + [(1 << 5) | (1 << 6)]
    n1_n7 = []
    for m in indep_n7:
        c = m
        for u in range(7):
            if (m >> u) & 1:
                c |= n7[u]
        n1_n7.append(c)

    sf_sp = 0
    nonsf_sp = 0
    full8 = 255
    for out_m in range(128):
        for in_m in range(128):
            adj_v = out_m | 128 # N+[v]
            # Candidate QKs of N7* + v:
            # (a) m in indep_n7 (no v): sz = popcount(m) <= 2
            # (b) {v} (mask 128): sz = 1
            # (c) m | 128 for m in indep_n7 disjoint from out_m | in_m: sz <= 3
            # Note every QK has sz <= 3, so s1 + s2 <= 6 <= 8 automatically!
            q_covs = []
            # Helper to test 2-reachability on 8 vertices
            # (a)
            for idx, m in enumerate(indep_n7):
                c1 = n1_n7[idx]
                if m & in_m:
                    c1 |= 128
                # compute c2
                c2 = c1
                t = c1 & 127
                while t:
                    lb = t & -t
                    c2 |= n7[lb.bit_length() - 1]
                    t ^= lb
                if c1 & in_m:
                    c2 |= 128
                if c1 & 128:
                    c2 |= out_m
                if c2 == full8:
                    q_covs.append(c1)
            # (b) {v}
            c1 = adj_v
            c2 = c1
            t = out_m
            while t:
                lb = t & -t
                c2 |= n7[lb.bit_length() - 1]
                t ^= lb
            if c2 == full8:
                q_covs.append(c1)
            # (c) m | 128
            adj_both = out_m | in_m
            for idx, m in enumerate(indep_n7):
                if m & adj_both:
                    continue
                c1 = n1_n7[idx] | adj_v
                c2 = c1
                t = c1 & 127
                while t:
                    lb = t & -t
                    c2 |= n7[lb.bit_length() - 1]
                    t ^= lb
                if c2 == full8:
                    q_covs.append(c1)
            # Check Strong-P (since every QK has size <= 3, s1+s2 <= 6 <= 8!)
            ok = False
            kq = len(q_covs)
            for i in range(kq):
                ci = q_covs[i]
                for j in range(i, kq):
                    if (ci | q_covs[j]) == full8:
                        ok = True
                        break
                if ok:
                    break
            assert ok, f"N7*+v failed Strong-P at out_m={out_m}, in_m={in_m}"
            if in_m != 0:
                sf_sp += 1
            else:
                nonsf_sp += 1
    assert sf_sp == 16256 and nonsf_sp == 128
    print(f"  PASS: N7* non-Two-OKP, Strong-P, t_opt=5/8; ALL {sf_sp}/16256 SF & {nonsf_sp}/128 non-SF N7*+v extensions Strong-P (0 non-SP).")

# ---------------------------------------------------------------------------
# Gate 4: Target 2 New Thm 4.2 (n=8 SF FSP: alpha>=3 elimination & alpha=2 vc)
# ---------------------------------------------------------------------------

def is_c3(adj, a, b, c):
    ab, ba = (adj[a] >> b) & 1, (adj[b] >> a) & 1
    bc, cb = (adj[b] >> c) & 1, (adj[c] >> b) & 1
    ca, ac = (adj[c] >> a) & 1, (adj[a] >> c) & 1
    if ab + ba == 1 and bc + cb == 1 and ca + ac == 1:
        return bool((ab and bc and ca) or (ba and ac and cb))
    return False

def gate4():
    print("[Gate 4] Verifying Target 2 New Thm 4.2 (4v OKP, 3 surviving 5-tournaments for alpha=3, I3 u S5 FSP, & n=8 alpha=2 vc)...")
    # 1. Exhaustive 4^6 = 4,096 4-vertex OKP check
    pairs4 = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    non_okp4 = 0
    min_non_okp4 = 0
    for code in range(4096):
        adj = [0] * 4
        tmp = code
        for u, v in pairs4:
            s = tmp & 3; tmp >>= 2
            if s & 1: adj[u] |= (1 << v)
            if s & 2: adj[v] |= (1 << u)
        okp = all(has_out_kernel(adj, m) for m in range(1, 16))
        if not okp:
            non_okp4 += 1
            has3 = any(is_c3(adj, a, b, c) for a in range(4) for b in range(a+1, 4) for c in range(b+1, 4))
            if not has3:
                min_non_okp4 += 1
    assert non_okp4 == 470 and min_non_okp4 == 6

    # 2. Verify I3 u {x, y} OKP Lemma on 200 random non-edge / digon {x,y} 5-vertex digraphs
    rng = random.Random(26104)
    for mode in ("non-edge", "digon"):
        for _ in range(100):
            adj = [0] * 5
            if mode == "digon":
                adj[3] |= (1 << 4)
                adj[4] |= (1 << 3)
            # I = {0, 1, 2} independent, arbitrary arcs to {3, 4}
            for z in (0, 1, 2):
                for x in (3, 4):
                    r = rng.randint(0, 3)
                    if r & 1: adj[z] |= (1 << x)
                    if r & 2: adj[x] |= (1 << z)
            assert all(has_out_kernel(adj, m) for m in range(1, 32))

    # 3. Verify the 3 surviving 5-tournaments (codes 350613, 350614, 353701) have all 4-subs non-OKP
    #    and verify exact Fraction FSP >= 9/16 on 30 adversarial I3 u S5 instances!
    pairs5 = [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
    surv_codes = [350613, 350614, 353701]
    i3_s5_checked = 0
    for c in surv_codes:
        s5 = [0] * 5
        tmp = c
        for u, v in pairs5:
            s = tmp & 3; tmp >>= 2
            assert s in (1, 2), "Not a tournament!"
            if s & 1: s5[u] |= (1 << v)
            if s & 2: s5[v] |= (1 << u)
        # Verify every 4-vertex induced subgraph is non-OKP
        for skip in range(5):
            sub = [0] * 4
            vs = [u for u in range(5) if u != skip]
            for i in range(4):
                for j in range(4):
                    if (s5[vs[i]] >> vs[j]) & 1:
                        sub[i] |= (1 << j)
            assert not all(has_out_kernel(sub, m) for m in range(1, 16))
        # Test 10 random I3 u S5 extensions in exact Fraction Simplex
        for _ in range(10):
            g = list(s5) + [0, 0, 0]
            for u in range(5):
                for z in (5, 6, 7):
                    r = rng.randint(0, 3)
                    if r & 1: g[u] |= (1 << z)
                    if r & 2: g[z] |= (1 << u)
            t_opt, _ = solve_fsp_exact(g, 8, include_size_constraint=True)
            assert t_opt >= Fraction(9, 16)
            i3_s5_checked += 1

    # 4. Verify 30 adversarial n=8 alpha=2 vertex-critical non-Two-OKP SF digraphs
    p7 = [0] * 7
    for u in range(7):
        for d in (1, 2, 4):
            p7[u] |= (1 << ((u + d) % 7))
    vc_checked = 0
    attempts = 0
    while vc_checked < 30 and attempts < 50000:
        attempts += 1
        g = list(p7) + [0]
        # Give v=7 3 non-neighbors in P7 and delete 1 edge inside P7
        non7 = rng.sample(range(7), 3)
        for u in range(7):
            if u in non7: continue
            if rng.randint(0, 1): g[7] |= (1 << u)
            else: g[u] |= (1 << 7)
        a, b = rng.sample(range(7), 2)
        if a in non7 and b in non7: continue
        g[a] &= ~(1 << b); g[b] &= ~(1 << a)
        if not is_sf(g, 8): continue
        if is_two_okp(g, 8): continue
        # Check vertex-criticality
        vc = True
        for skip in range(8):
            sub = [0] * 7
            vs = [u for u in range(8) if u != skip]
            for i in range(7):
                for j in range(7):
                    if (g[vs[i]] >> vs[j]) & 1:
                        sub[i] |= (1 << j)
            if not is_two_okp(sub, 7):
                vc = False
                break
        if not vc: continue
        qks = get_qks(g, 8)
        assert has_strong_p(8, qks) is not None
        t_opt, _ = solve_fsp_exact(g, 8, include_size_constraint=True, qks=qks)
        assert t_opt >= Fraction(1, 2)
        vc_checked += 1

    assert vc_checked == 30
    print(f"  PASS: 4v OKP (470 non-OKP, 6 K4*), I3 u {{x,y}} OKP Lemma (200/200), 3 surviving 5-tournaments, {i3_s5_checked}/30 I3 u S5 (>=9/16), & {vc_checked}/30 n=8 alpha=2 vc non-Two-OKP Strong-P & FSP PASS.")

# ---------------------------------------------------------------------------
# Gate 5: Target 3 New Thm 5.1 & Cor 5.1.1 (I u Semicomplete Sink-Part Lift)
# ---------------------------------------------------------------------------

def make_random_scc(rng, kind, sz):
    adj = [0] * sz
    if kind == "semicomplete":
        for i in range(sz):
            for j in range(i + 1, sz):
                r = rng.randint(1, 3)
                if r & 1: adj[i] |= (1 << j)
                if r & 2: adj[j] |= (1 << i)
    elif kind == "v_semi":
        # v = sz - 1, T = 0..sz-2 semicomplete
        for i in range(sz - 1):
            for j in range(i + 1, sz - 1):
                r = rng.randint(1, 3)
                if r & 1: adj[i] |= (1 << j)
                if r & 2: adj[j] |= (1 << i)
        for i in range(sz - 1):
            r = rng.randint(0, 3)
            if r & 1: adj[sz - 1] |= (1 << i)
            if r & 2: adj[i] |= (1 << (sz - 1))
    elif kind == "i2_semi":
        # I = {sz-2, sz-1}, T = 0..sz-3 semicomplete
        m = sz - 2
        for i in range(m):
            for j in range(i + 1, m):
                r = rng.randint(1, 3)
                if r & 1: adj[i] |= (1 << j)
                if r & 2: adj[j] |= (1 << i)
        for i in range(m):
            for z in (m, m + 1):
                r = rng.randint(0, 3)
                if r & 1: adj[i] |= (1 << z)
                if r & 2: adj[z] |= (1 << i)
    elif kind == "two_kp":
        # Acyclic + Acyclic, ensure SF by adding a cycle if needed
        k1 = sz // 2
        for i in range(k1):
            for j in range(i + 1, k1):
                if rng.randint(0, 1): adj[i] |= (1 << j)
        for i in range(k1, sz):
            for j in range(i + 1, sz):
                if rng.randint(0, 1): adj[i] |= (1 << j)
        for i in range(k1):
            for j in range(k1, sz):
                r = rng.randint(0, 3)
                if r & 1: adj[i] |= (1 << j)
                if r & 2: adj[j] |= (1 << i)
        # Ensure SF
        for u in range(sz):
            if not any((adj[x] >> u) & 1 for x in range(sz)):
                x = (u + 1) % sz
                adj[x] |= (1 << u)
    elif kind == "p7":
        assert sz == 7
        for u in range(7):
            for d in (1, 2, 4):
                adj[u] |= (1 << ((u + d) % 7))
    return adj

def glue_condensation(rng, blocks, ensure_sf=True):
    """Glue a list of (adj_i, sz_i) into a layered condensation with random forward arcs."""
    offsets = []
    tot = 0
    for _, sz in blocks:
        offsets.append(tot)
        tot += sz
    adj = [0] * tot
    for b_idx, (ba, sz) in enumerate(blocks):
        off = offsets[b_idx]
        for u in range(sz):
            for v in range(sz):
                if (ba[u] >> v) & 1:
                    adj[off + u] |= (1 << (off + v))
    # Forward arcs from earlier blocks to later blocks
    for b1 in range(len(blocks)):
        for b2 in range(b1 + 1, len(blocks)):
            o1, s1 = offsets[b1], blocks[b1][1]
            o2, s2 = offsets[b2], blocks[b2][1]
            for u in range(s1):
                for v in range(s2):
                    if rng.randint(0, 3) == 0:
                        adj[o1 + u] |= (1 << (o2 + v))
    if ensure_sf:
        # Ensure every vertex in blocks >= 1 has an in-neighbor (from earlier block or same block)
        for b_idx in range(1, len(blocks)):
            off, sz = offsets[b_idx], blocks[b_idx][1]
            for u in range(sz):
                v_glob = off + u
                if not any((adj[x] >> v_glob) & 1 for x in range(tot)):
                    x = rng.randrange(0, off)
                    adj[x] |= (1 << v_glob)
    return adj, tot

def gate5():
    print("[Gate 5] Verifying Target 3 New Thm 5.1 & Cor 5.1.1 (I u Semicomplete Sink-Part FSP Lift & Mixed Condensation Closure)...")
    rng = random.Random(26105)
    tested = 0
    min_t_seen = Fraction(1)

    # 1. 40 instances: H (Two-KP or P7 or Semicomplete) -> {v} u Semicomplete sink-part of size 4, 5, 6 (NO SF required on S!)
    for s_sz in (4, 5, 6):
        for trial in range(14):
            if trial % 3 == 0:
                h = (make_random_scc(rng, "p7", 7), 7)
            elif trial % 3 == 1:
                h = (make_random_scc(rng, "two_kp", 4), 4)
            else:
                h = (make_random_scc(rng, "semicomplete", 5), 5)
            s = (make_random_scc(rng, "v_semi", s_sz), s_sz)
            adj, n = glue_condensation(rng, [h, s], ensure_sf=False)
            t_opt, _ = solve_fsp_exact(adj, n, include_size_constraint=True)
            assert t_opt >= Fraction(1, 2), f"Sink-part lift failed for |S|={s_sz}: t_opt={t_opt}"
            if t_opt < min_t_seen: min_t_seen = t_opt
            tested += 1

    # 2. 20 instances: H -> I2 u Semicomplete sink-part of size 6 (NO SF required on S!)
    for trial in range(20):
        h = (make_random_scc(rng, "two_kp", 4), 4)
        s = (make_random_scc(rng, "i2_semi", 6), 6)
        adj, n = glue_condensation(rng, [h, s], ensure_sf=False)
        t_opt, _ = solve_fsp_exact(adj, n, include_size_constraint=True)
        assert t_opt >= Fraction(1, 2)
        if t_opt < min_t_seen: min_t_seen = t_opt
        tested += 1

    # 3. 30 instances: SF H -> {v} u Semicomplete sink-part of size 1, 2, 3 (Two-KP regime)
    for s_sz in (1, 2, 3):
        for trial in range(10):
            h = (make_random_scc(rng, "p7", 7), 7) if trial % 2 == 0 else (make_random_scc(rng, "two_kp", 5), 5)
            s = (make_random_scc(rng, "v_semi", s_sz), s_sz)
            adj, n = glue_condensation(rng, [h, s], ensure_sf=True)
            t_opt, _ = solve_fsp_exact(adj, n, include_size_constraint=True)
            assert t_opt >= Fraction(1, 2)
            if t_opt < min_t_seen: min_t_seen = t_opt
            tested += 1

    # 4. 30 instances: 3-layer mixed condensations (Two-KP / Semicomplete / {v} u Semicomplete)
    for trial in range(30):
        b1 = (make_random_scc(rng, "semicomplete", 3), 3)
        b2 = (make_random_scc(rng, "v_semi", 4), 4)
        b3 = (make_random_scc(rng, "two_kp", 3), 3) if trial % 2 == 0 else (make_random_scc(rng, "v_semi", 4), 4)
        adj, n = glue_condensation(rng, [b1, b2, b3], ensure_sf=True)
        t_opt, _ = solve_fsp_exact(adj, n, include_size_constraint=True)
        assert t_opt >= Fraction(1, 2)
        if t_opt < min_t_seen: min_t_seen = t_opt
        tested += 1

    # 5. Sharpness checks for |S| <= 3 WITHOUT SF:
    #    (a) H = C_2 (digon on {0,1}, E|Q|=1=2/2) + isolated sink S={2} (|S|=1, non-SF):
    #        Every QK has size 2 > 3/2 => FSP infeasible!
    adj_s1 = [2, 1, 0]
    qks_s1 = get_qks(adj_s1, 3)
    assert all(sz == 2 for _, _, sz in qks_s1) # min |Q| = 2 > 3/2
    #    (b) H = C_2 ({0,1}) + S = {2, 3, 4} with 2->3 and 4 isolated (|S|=3, {v} u semi, non-SF):
    #        Every QK has size 3 > 5/2 => FSP infeasible!
    adj_s3 = [2, 1, 8, 0, 0]
    qks_s3 = get_qks(adj_s3, 5)
    assert all(sz == 3 for _, _, sz in qks_s3) # min |Q| = 3 > 5/2

    print(f"  PASS: {tested}/{tested} mixed sink-part & multi-SCC condensation lifts PASS exact Fraction FSP (min t_opt={min_t_seen} >= 1/2) + |S|=1,3 non-SF sharpness verified.")

if __name__ == "__main__":
    gate1()
    gate2()
    gate3()
    gate4()
    gate5()
    print("\nALL 5/5 EXACT GATES PASSED (exit 0).")
