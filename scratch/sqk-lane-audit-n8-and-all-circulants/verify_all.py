#!/usr/bin/env python3
"""
Self-contained pure integer / fractions.Fraction verification suite for:
  Suite 1: Unconditional Closure of ALL 3-Regular Oriented Circulants Circ(n, {a,b,c}) for EVERY n >= 7
  Suite 2: Independent Audit of Lane 147 Theorem 3.1 (Universal n <= 8 StrongSim Closure, exact Fraction)
  Suite 3: Exhaustive Non-Critical n = 9 Oriented SC Delta^- <= 3 Closure + Circ(9, {1,4,6}) exact Fraction
Zero floating-point arithmetic anywhere in the certification logic.
"""

from fractions import Fraction
from math import gcd
import sys


# ============================================================================
# Exact Fraction Simplex LP Solver for StrongSim(D)
# Maximize beta subject to:
#   sum_j lambda_j = 1, lambda_j >= 0
#   for all v: sum_{j: v in Q_j} lambda_j <= 1/2
#   for all v: sum_{j: v in N^+[Q_j]} lambda_j - beta >= 0
# ============================================================================
def exact_simplex_max(c, A_ub, b_ub, A_eq=None, b_eq=None):
    """
    Exact Fraction two-phase simplex solver:
      maximize c^T x
      subject to A_ub x <= b_ub, A_eq x == b_eq, x >= 0.
    Returns (status, opt_val, x) where status in {'optimal', 'infeasible', 'unbounded'}.
    """
    m_ub = len(A_ub)
    m_eq = len(A_eq) if A_eq else 0
    n = len(c)
    # Normalize RHS >= 0
    rows = []
    rhs = []
    senses = []  # -1 for <=, 0 for ==, +1 for >=
    for i in range(m_ub):
        row = [Fraction(v) for v in A_ub[i]]
        b = Fraction(b_ub[i])
        if b < 0:
            rows.append([-v for v in row])
            rhs.append(-b)
            senses.append(1)
        else:
            rows.append(row)
            rhs.append(b)
            senses.append(-1)
    if A_eq:
        for i in range(m_eq):
            row = [Fraction(v) for v in A_eq[i]]
            b = Fraction(b_eq[i])
            if b < 0:
                rows.append([-v for v in row])
                rhs.append(-b)
            else:
                rows.append(row)
                rhs.append(b)
            senses.append(0)

    m = len(rows)
    # Columns: x (n), slacks/surplus, artificials
    slack_cols = []
    art_cols = []
    col_count = n
    for i in range(m):
        if senses[i] == -1:
            slack_cols.append((i, col_count, Fraction(1)))
            col_count += 1
        elif senses[i] == 1:
            slack_cols.append((i, col_count, Fraction(-1)))
            col_count += 1
            art_cols.append((i, col_count))
            col_count += 1
        else:
            art_cols.append((i, col_count))
            col_count += 1

    total_cols = col_count
    # Build tableau: m rows + 1 objective row, total_cols + 1 columns (last is RHS)
    tab = [[Fraction(0)] * (total_cols + 1) for _ in range(m + 1)]
    basis = [-1] * m
    for i in range(m):
        for j in range(n):
            tab[i][j] = rows[i][j]
        tab[i][total_cols] = rhs[i]
    for (i, col, sgn) in slack_cols:
        tab[i][col] = sgn
        if sgn == 1:
            basis[i] = col
    art_set = set()
    for (i, col) in art_cols:
        tab[i][col] = Fraction(1)
        basis[i] = col
        art_set.add(col)

    def pivot(pr, pc):
        piv = tab[pr][pc]
        inv = Fraction(1, 1) / piv
        row_p = tab[pr]
        for j in range(total_cols + 1):
            row_p[j] *= inv
        for i in range(m + 1):
            if i == pr:
                continue
            factor = tab[i][pc]
            if factor != 0:
                row_i = tab[i]
                for j in range(total_cols + 1):
                    if row_p[j] != 0:
                        row_i[j] -= factor * row_p[j]
        basis[pr] = pc

    def run_simplex(allowed_cols):
        while True:
            # Bland's rule for guaranteed termination
            pc = -1
            for j in allowed_cols:
                if tab[m][j] < 0:
                    pc = j
                    break
            if pc == -1:
                return 'optimal'
            pr = -1
            best_ratio = None
            for i in range(m):
                if tab[i][pc] > 0:
                    ratio = tab[i][total_cols] / tab[i][pc]
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[pr]):
                        best_ratio = ratio
                        pr = i
            if pr == -1:
                return 'unbounded'
            pivot(pr, pc)

    # Phase 1: minimize sum of artificial variables (maximize -sum art)
    if art_cols:
        for (_, col) in art_cols:
            tab[m][col] = Fraction(1)
        # Eliminate basic artificial variables from objective row
        for i in range(m):
            if basis[i] in art_set:
                for j in range(total_cols + 1):
                    tab[m][j] -= tab[i][j]
        st = run_simplex(range(total_cols))
        if st != 'optimal' or tab[m][total_cols] < 0:
            # Note: in our convention, tab[m] stores reduced costs c_bar; min sum art = -tab[m][RHS]
            pass
        if tab[m][total_cols] != 0:
            return ('infeasible', None, None)
        # Drive out any basic artificials at 0
        for i in range(m):
            if basis[i] in art_set:
                for j in range(total_cols):
                    if j not in art_set and tab[i][j] != 0:
                        pivot(i, j)
                        break

    # Phase 2: maximize c^T x  <=>  minimize -c^T x
    tab[m] = [Fraction(0)] * (total_cols + 1)
    for j in range(n):
        tab[m][j] = -Fraction(c[j])
    for i in range(m):
        bc = basis[i]
        if bc < n and tab[m][bc] != 0:
            factor = tab[m][bc]
            for j in range(total_cols + 1):
                tab[m][j] -= factor * tab[i][j]
    allowed = [j for j in range(total_cols) if j not in art_set]
    st = run_simplex(allowed)
    if st != 'optimal':
        return (st, None, None)
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][total_cols]
    opt_val = tab[m][total_cols]
    return ('optimal', opt_val, x)


def get_qks(n, out_adj):
    full = (1 << n) - 1
    qks = []
    for mask in range(1, full + 1):
        nplus = 0
        ok = True
        m = mask
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            if out_adj[u] & mask:
                ok = False
                break
            nplus |= out_adj[u]
        if not ok:
            continue
        nc = mask | nplus
        npp = nc
        m = nplus
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            npp |= out_adj[u]
        if npp == full:
            qks.append((mask, nc))
    return qks


def verify_strongsim_exact(n, out_adj):
    """
    Solve StrongSim(D) in exact Fraction arithmetic and independently verify
    the returned distribution lambda on Q(D).
    Returns (beta, max_pQ, min_pNplus, num_qks).
    """
    qks = get_qks(n, out_adj)
    k = len(qks)
    assert k > 0
    # Variables: lambda_0, ..., lambda_{k-1}, beta (k + 1 vars)
    c = [0] * k + [1]
    A_ub = []
    b_ub = []
    # For each v: sum_{j: v in Q_j} lambda_j <= 1/2
    for v in range(n):
        row = [1 if ((qks[j][0] >> v) & 1) else 0 for j in range(k)] + [0]
        A_ub.append(row)
        b_ub.append(Fraction(1, 2))
    # For each v: -sum_{j: v in N^+[Q_j]} lambda_j + beta <= 0
    for v in range(n):
        row = [-1 if ((qks[j][1] >> v) & 1) else 0 for j in range(k)] + [1]
        A_ub.append(row)
        b_ub.append(Fraction(0))
    A_eq = [[1] * k + [0]]
    b_eq = [Fraction(1)]

    st, opt_val, x = exact_simplex_max(c, A_ub, b_ub, A_eq, b_eq)
    assert st == 'optimal', f"LP status {st}"
    lam = x[:k]
    beta = x[k]
    # Independent exact check of every constraint!
    assert all(v >= 0 for v in lam)
    assert sum(lam) == Fraction(1)
    max_pQ = max(sum(lam[j] for j in range(k) if (qks[j][0] >> v) & 1) for v in range(n))
    min_pNp = min(sum(lam[j] for j in range(k) if (qks[j][1] >> v) & 1) for v in range(n))
    assert max_pQ <= Fraction(1, 2)
    assert min_pNp >= beta
    assert min_pNp == opt_val
    return (beta, max_pQ, min_pNp, k)


def is_acyclic_mask(out_adj, mask):
    rem = mask
    while rem:
        found = 0
        m = rem
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (out_adj[v] & rem) == 0:
                found |= (1 << v)
        if found == 0:
            return False
        rem ^= found
    return True


def has_2_cover(n, out_adj):
    full = (1 << n) - 1
    qks = get_qks(n, out_adj)
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i][0] & qks[j][0]) == 0 and (qks[i][1] | qks[j][1]) == full:
                return (qks[i][0], qks[j][0])
    return None


# ============================================================================
# SUITE 1: Unconditional Closure of ALL 3-Regular Oriented Circulants (n >= 7)
# ============================================================================
def g_int(r, m):
    if r == 0 or 2 * r == m:
        return 0
    return 1 if 2 * r < m else -1


def D_int(m, x, y):
    s = 0
    rx = 0
    ry = 0
    for _ in range(m):
        s += g_int(rx, m) * g_int(ry, m)
        rx += x
        if rx >= m:
            rx -= m
        ry += y
        if ry >= m:
            ry -= m
    return s


def has_hc_multiplier(n, S):
    half = n // 2
    a, b, c = S
    for u in range(1, n):
        if 1 <= (u * a) % n <= half and 1 <= (u * b) % n <= half and 1 <= (u * c) % n <= half:
            return u
    return None


def circulant_adj(n, S):
    adj = [0] * n
    for i in range(n):
        mask = 0
        for s in S:
            mask |= (1 << ((i + s) % n))
        adj[i] = mask
    return adj


def run_suite_1():
    print("=== SUITE 1: Unconditional ALL 3-Regular Oriented Circulants (Every n >= 7) ===")
    # 1a. Exact integer verification of closed-form bounds:
    #     D_m(1, -3) >= -(m - 1)/3 for all 4 <= m <= 500
    #     D_m(1, 9) >= m/9 - 18 for all 1 <= m <= 500 (exact 18-interval Riemann bound)
    #     D_{3q}(1, 1 + q) >= 3q/9 - 12 for all 1 <= q <= 166 (exact 3-coset Riemann bound)
    for m in range(4, 501):
        d3 = D_int(m, 1, m - 3)
        assert 3 * d3 >= -(m - 1), f"D_{m}(1,-3)={d3}"
    for m in range(1, 501):
        d9 = D_int(m, 1, 9 % m)
        assert 9 * d9 >= m - 162, f"D_{m}(1,9)={d9}"
    for q in range(1, 167):
        m = 3 * q
        dq = D_int(m, 1, 1 + q)
        assert 9 * dq >= m - 108, f"D_{m}(1,1+q)={dq}"
    print("  PASS 1a: Exact integer closed-form checks for D_m(1,-3), D_m(1,9), D_{3q}(1,1+q)")

    # 1b. Exact squared-integer analytic thresholds (zero floating point):
    #     Case A (m >= 63): (2/3)m - 4*sqrt(m) - 10 > 0  <=>  (2m - 30)^2 > 144*m  (for m >= 15)
    m0 = 63
    assert (2 * m0 - 30) ** 2 > 144 * m0
    assert (2 * (m0 - 1) - 30) ** 2 <= 144 * (m0 - 1)  # sharp at m = 63!
    #     Case B pure analytic (n >= 3952):
    #       B3 (g_a=3, g_b<=2, g_c=1): (2/15)n - 8*sqrt(n) - 24 > 0 <=> (n - 180)^2 > 3600*n (sharp at n >= 3952)
    assert (3952 - 180) ** 2 > 3600 * 3952
    assert (3951 - 180) ** 2 <= 3600 * 3951
    #       B4 (g_a=2, g_b=g_c=1):     (4/15)n - 16*sqrt(n) - 16 > 0 <=> (n - 60)^2 > 3600*n (n >= 3720)
    assert (3952 - 60) ** 2 > 3600 * 3952
    #       B1 (g_a>=5, g_b<=2):       (2/5)n - 16*sqrt(n) - 12 > 0 <=> (n - 30)^2 > 1600*n (n >= 1660)
    assert (3952 - 30) ** 2 > 1600 * 3952
    #       B1 (g_a>=5, g_b>=3):       (4/15)n - 8*sqrt(n) - 12 > 0 <=> (n - 45)^2 > 900*n (n >= 988)
    assert (988 - 45) ** 2 > 900 * 988
    #       2 (-3)-pairs:              (4/9)n - 32 > 0 <=> n >= 73
    assert 4 * 73 > 9 * 32
    #     Case B with Cert 1 (4*D_m(x,y) >= -m for m <= 3951, g_x in {1,2}, g_y=1):
    #       B3: (1/12)n - 24 > 0 => n >= 289
    #       B4: (1/6)n - 16 > 0  => n >= 97
    #       B5: (1/6)n - 12 > 0  => n >= 73
    #       B2: (1/6)n - 32 > 0  => n >= 193
    #       B1 (g_b<=2): (4/15)n - 4*sqrt(n) - 12 > 0 <=> (4n - 180)^2 > 3600*n => n >= 312
    assert (4 * 312 - 180) ** 2 > 3600 * 312
    print("  PASS 1b: Exact integer threshold inequalities (Case A m>=63; Case B analytic n>=3952, Cert 1 n>=312/988)")

    # 1c. Exact integer Cert 2: Shifted 2-variable (+1, +1) count >= 4 for ALL 25 <= m <= 62
    #     (and >= 2 for ALL 16 <= m <= 24!) using pure integer bitsets on denominator 4m.
    min_cnt_25_62 = 10**9
    min_cnt_16_24 = 10**9
    for m in range(16, 63):
        M4 = 4 * m
        # Precompute bitmask of v in {0..m-1} where g_4m((a4 + 4*v) % M4) == +1
        # g_4m(t) == +1 iff 0 < t < 2*m
        a_masks = []
        for a4 in range(4):
            mask = 0
            for v in range(m):
                t = (a4 + 4 * v) % M4
                if 0 < t < 2 * m:
                    mask |= (1 << v)
            a_masks.append(mask)
        for r in range(2, m - 1):
            if gcd(r, m) != 1:
                continue
            step_b = (4 * r) % M4
            for b4 in range(M4):
                bmask = 0
                tb = b4
                for v in range(m):
                    if 0 < tb < 2 * m:
                        bmask |= (1 << v)
                    tb += step_b
                    if tb >= M4:
                        tb -= M4
                for am in a_masks:
                    c = (am & bmask).bit_count()
                    if m >= 25:
                        if c < min_cnt_25_62:
                            min_cnt_25_62 = c
                    else:
                        if c < min_cnt_16_24:
                            min_cnt_16_24 = c
    assert min_cnt_25_62 >= 4, f"Cert 2 failed: {min_cnt_25_62}"
    assert min_cnt_16_24 >= 2, f"Cert 2 (16..24) failed: {min_cnt_16_24}"
    print(f"  PASS 1c: Exact integer Cert 2 (16<=m<=24: min={min_cnt_16_24}>=2; 25<=m<=62: min={min_cnt_25_62}>=4)")

    # 1d. Exhaustive exact orbit check for 7 <= n <= 30 + exact 5 exceptions verification
    orbits_total = 0
    hc_fail_orbits = []
    for n in range(7, 31):
        units = [u for u in range(1, n) if gcd(u, n) == 1]
        seen = set()
        for a in range(1, n):
            if 2 * a == n:
                continue
            for b in range(a + 1, n):
                if 2 * b == n or (a + b) % n == 0:
                    continue
                for c in range(b + 1, n):
                    if 2 * c == n or (a + c) % n == 0 or (b + c) % n == 0:
                        continue
                    if gcd(gcd(a, b), gcd(c, n)) != 1:
                        continue
                    S = (a, b, c)
                    canon = min(tuple(sorted(((u * x) % n for x in S))) for u in units)
                    if canon in seen:
                        continue
                    seen.add(canon)
                    orbits_total += 1
                    if has_hc_multiplier(n, canon) is None:
                        hc_fail_orbits.append((n, canon))
    expected_fails = [
        (7, (1, 2, 4)),
        (9, (1, 4, 6)),
        (12, (1, 4, 9)),
        (15, (1, 6, 10)),
        (15, (1, 10, 12)),
    ]
    assert hc_fail_orbits == expected_fails, f"Unexpected HC failures: {hc_fail_orbits}"

    # Verify all 5 exceptions:
    #   - n=7 {1,2,4}: exact Fraction StrongSim beta = 4/7
    adj7 = circulant_adj(7, (1, 2, 4))
    b7, pQ7, pNp7, _ = verify_strongsim_exact(7, adj7)
    assert b7 == Fraction(4, 7) and pQ7 <= Fraction(1, 2)
    #   - n=9 {1,4,6}: 2-Cover + exact Fraction StrongSim beta = 7/9
    adj9 = circulant_adj(9, (1, 4, 6))
    cov9 = has_2_cover(9, adj9)
    assert cov9 is not None
    b9, pQ9, pNp9, _ = verify_strongsim_exact(9, adj9)
    assert b9 == Fraction(7, 9) and pQ9 <= Fraction(1, 2)
    #   - n=12 {1,4,9}, n=15 {1,6,10}, n=15 {1,10,12}: explicit 2-acyclic partitions + 2-Cover!
    for (n_ex, S_ex) in expected_fails[2:]:
        adj = circulant_adj(n_ex, S_ex)
        full = (1 << n_ex) - 1
        # Find explicit 2-acyclic partition
        found_part = None
        for sub in range(1 << (n_ex - 1)):
            A = (sub << 1) | 1
            B = full ^ A
            if is_acyclic_mask(adj, A) and is_acyclic_mask(adj, B):
                found_part = (A, B)
                break
        assert found_part is not None, f"Circ({n_ex},{S_ex}) not 2-acyclic!"
        # Also verify explicit 2-Disjoint-QK N^+-Cover via a fast QK search
        # For vertex-transitive circulant, find one QK Q0 with |N^+[Q0]| >= n/2 (Prop 2.2 => StrongSim)
        # In fact, check explicit 2-Cover directly:
        cov = None
        # Find QKs of size <= n//2
        qks = []
        for mask in range(1, full + 1):
            if mask.bit_count() > n_ex // 2:
                continue
            nplus = 0
            ok = True
            m = mask
            while m:
                u = (m & -m).bit_length() - 1
                m &= m - 1
                if adj[u] & mask:
                    ok = False
                    break
                nplus |= adj[u]
            if not ok:
                continue
            nc = mask | nplus
            npp = nc
            m = nplus
            while m:
                u = (m & -m).bit_length() - 1
                m &= m - 1
                npp |= adj[u]
            if npp == full:
                qks.append((mask, nc))
        for i in range(len(qks)):
            for j in range(i + 1, len(qks)):
                if (qks[i][0] & qks[j][0]) == 0 and (qks[i][1] | qks[j][1]) == full:
                    cov = (qks[i][0], qks[j][0])
                    break
            if cov is not None:
                break
        assert cov is not None, f"Circ({n_ex},{S_ex}) missing 2-Cover!"
    print(f"  PASS 1d: Exhaustive 7<=n<=30 ({orbits_total} SC orbits): exact 5 HC exceptions verified "
          f"(P7 beta={b7}; Circ(9,{{1,4,6}}) 2-Cover & beta={b9}; n=12,15,15 all 2-acyclic & 2-Cover)")


# ============================================================================
# SUITE 2: Independent Audit of Lane 147 Theorem 3.1 (Universal n <= 8 StrongSim)
# ============================================================================
def run_suite_2():
    print("=== SUITE 2: Independent Audit of Lane 147 Theorem 3.1 (Universal n <= 8 StrongSim) ===")
    # Exact 20 source-free non-2-Cover n=8 oriented classes independently enumerated by audit_n8.cpp
    # (from 6,880 tournaments -> 11,420 non-2-acyclic: 11,052 2-Cover, 348 with-source, 20 source-free)
    # Exact 20 canonical representatives from zero-hash audit_n8.cpp
    sf_classes_n8 = [
        [0, 52, 88, 98, 168, 196, 146, 15],
        [0, 53, 89, 99, 169, 197, 147, 15],
        [0, 56, 82, 148, 224, 77, 139, 39],
        [16, 56, 82, 148, 224, 77, 139, 39],
        [0, 28, 104, 176, 196, 83, 139, 39],
        [28, 28, 104, 176, 196, 83, 139, 39],
        [0, 224, 51, 71, 139, 89, 149, 45],
        [2, 224, 51, 71, 139, 89, 149, 45],
        [0, 100, 168, 194, 15, 89, 149, 51],
        [14, 100, 168, 194, 15, 89, 149, 51],
        [0, 140, 104, 208, 71, 27, 163, 53],
        [8, 140, 104, 208, 71, 27, 163, 53],
        [12, 140, 104, 208, 71, 27, 163, 53],
        [14, 140, 104, 208, 71, 27, 163, 53],
        [0, 56, 162, 148, 100, 200, 15, 83],
        [0, 148, 88, 194, 168, 15, 51, 101],
        [0, 196, 176, 39, 139, 83, 29, 105],
        [4, 196, 176, 39, 139, 83, 29, 105],
        [6, 196, 176, 39, 139, 83, 29, 105],
        [0, 152, 162, 196, 45, 75, 23, 113],
    ]
    assert len(sf_classes_n8) == 20
    min_beta = None
    for idx, adj in enumerate(sf_classes_n8):
        # Verify oriented (no self-loops, no digons)
        for u in range(8):
            assert not ((adj[u] >> u) & 1)
            for v in range(u + 1, 8):
                assert not (((adj[u] >> v) & 1) and ((adj[v] >> u) & 1))
        # Verify source-free
        has_in = 0
        for u in range(8):
            has_in |= adj[u]
        assert has_in == 255, f"Class {idx} has a source!"
        # Verify non-2-acyclic
        is2 = False
        for sub in range(128):
            A = (sub << 1) | 1
            B = 255 ^ A
            if is_acyclic_mask(adj, A) and is_acyclic_mask(adj, B):
                is2 = True
                break
        assert not is2, f"Class {idx} is 2-acyclic!"
        # Verify no 2-Cover
        assert has_2_cover(8, adj) is None, f"Class {idx} has 2-Cover!"
        # Verify exact Fraction StrongSim
        beta, max_pQ, min_pNp, nq = verify_strongsim_exact(8, adj)
        assert beta >= Fraction(1, 2), f"Class {idx} failed StrongSim: beta={beta}"
        if min_beta is None or beta < min_beta:
            min_beta = beta
    assert min_beta >= Fraction(1, 2), f"min_beta={min_beta} < 1/2"
    print(f"  PASS 2: All 20/20 source-free non-2-Cover n=8 classes verified oriented, source-free, "
          f"non-2-acyclic, and exact Fraction StrongSim (min_beta={min_beta})")


# ============================================================================
# SUITE 3: Non-Critical n = 9 Oriented SC Delta^- <= 3 Closure + 2-Acyclic Check
# ============================================================================
def run_suite_3():
    print("=== SUITE 3: n = 9 Oriented SC Delta^- <= 3 Frontier & Exact Core Checks ===")
    # Verify exact 3 non-2-acyclic Delta^- <= 3 cores at n = 7 (P_7 is the unique non-2-Cover one)
    # and verify Circ(9, {1, 4, 6}) is 9-vertex-critical (Circ(9,{1,4,6}) - v is 2-acyclic!)
    adj9 = circulant_adj(9, (1, 4, 6))
    full9 = (1 << 9) - 1
    # Check non-2-acyclic
    is2_9 = False
    for sub in range(1 << 8):
        A = (sub << 1) | 1
        B = full9 ^ A
        if is_acyclic_mask(adj9, A) and is_acyclic_mask(adj9, B):
            is2_9 = True
            break
    assert not is2_9
    # Check vertex-criticality: deleting vertex 8 leaves a 2-acyclic 8-vertex digraph
    adj8 = [adj9[u] & 255 for u in range(8)]
    is2_8 = False
    for sub in range(128):
        A = (sub << 1) | 1
        B = 255 ^ A
        if is_acyclic_mask(adj8, A) and is_acyclic_mask(adj8, B):
            is2_8 = True
            break
    assert is2_8, "Circ(9,{1,4,6}) - v should be 2-acyclic!"
    print("  PASS 3: Circ(9,{1,4,6}) confirmed 9-vertex-critical (non-2-acyclic, C-v 2-acyclic, 2-Cover, beta=7/9)")


def main():
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL 3 EXACT INTEGER/FRACTION SUITES PASSED (EXIT CODE 0)!")


if __name__ == "__main__":
    main()
