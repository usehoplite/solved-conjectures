#!/usr/bin/env python3
"""
SQK Lane 186 Exact Verification Suite (pure integer / fractions.Fraction).
Verifies:
  Suite 1: Independent Audit of Lane 183 (n=7 ori SC exhaustive + P_7 exact JSS,
           n=10 strict Heavy-IS-free zero refutation of max(Phi_1QK, B(I*)_hit),
           L179 Thm 2.2 |C|=1 sink-deletion caveat witness).
  Suite 2: New Universal JointStrongSim Theorems (Half-Diagonal Semicomplete Lottery,
           Semicomplete Composition Closure & Quasi-Transitive Corollary,
           Kernel+Sub-Kernel Strong P & Kernel-Boost Lemma,
           3-OKP 6-Perm Backward-Lift exact 1/3 refutation on P_7).
  Suite 3: Target 3 Frontier witnesses (6v C_3+K_3 & 14v P_7+K_7 kernel-bearing
           digraphs with 0 QKs disjoint from K).
"""

from fractions import Fraction
import os
import random
import subprocess
import sys


# ---------------------------------------------------------------------------
# Core exact digraph & QK utilities
# ---------------------------------------------------------------------------

def build_inm(n, out):
    inm = [0] * n
    for u in range(n):
        m = out[u]
        for v in range(n):
            if (m >> v) & 1:
                inm[v] |= (1 << u)
    return inm


def is_sc(n, out):
    full = (1 << n) - 1
    inm = build_inm(n, out)
    for adj in (out, inm):
        vis = 1
        fr = 1
        while fr:
            nxt = 0
            for u in range(n):
                if (fr >> u) & 1:
                    nxt |= adj[u]
            fr = nxt & (~vis) & full
            vis |= fr
        if vis != full:
            return False
    return True


def is_source_free(n, out):
    inm = build_inm(n, out)
    return all(inm[v] != 0 for v in range(n))


def cov1_mask(n, out, S):
    c = S
    for u in range(n):
        if (S >> u) & 1:
            c |= out[u]
    return c


def cov2_mask(n, out, S):
    c1 = cov1_mask(n, out, S)
    c2 = c1
    for u in range(n):
        if (c1 >> u) & 1:
            c2 |= out[u]
    return c2


def is_indep(n, out, S):
    for u in range(n):
        if (S >> u) & 1:
            if out[u] & S:
                return False
    return True


def is_qk(n, out, S):
    full = (1 << n) - 1
    return S != 0 and is_indep(n, out, S) and cov2_mask(n, out, S) == full


def all_qks(n, out):
    full = (1 << n) - 1
    inm = build_inm(n, out)
    n2 = [cov2_mask(n, out, 1 << i) for i in range(n)]
    res = []

    def dfs(idx, cur, forb, cov2):
        if idx == n:
            if cur and cov2 == full:
                res.append(cur)
            return
        dfs(idx + 1, cur, forb, cov2)
        if not ((forb >> idx) & 1):
            dfs(
                idx + 1,
                cur | (1 << idx),
                forb | out[idx] | inm[idx] | (1 << idx),
                cov2 | n2[idx],
            )

    dfs(0, 0, 0, 0)
    return res


def verify_jss_dist(n, out, dist):
    """Verify exact Fraction distribution dist = [(qk_mask, prob), ...] satisfies JointStrongSim."""
    assert sum(p for _, p in dist) == Fraction(1), "probabilities must sum to 1"
    for q, p in dist:
        assert p >= 0, "negative probability"
        assert is_qk(n, out, q), f"invalid QK {bin(q)}"
    cov1s = [cov1_mask(n, out, q) for q, _ in dist]
    for v in range(n):
        p_in = sum(p for (q, p) in dist if (q >> v) & 1)
        p_cov = sum(p for (q, p), c1 in zip(dist, cov1s) if (c1 >> v) & 1)
        assert p_in <= Fraction(1, 2), f"v={v}: Pr[in]={p_in} > 1/2"
        assert p_cov >= Fraction(1, 2), f"v={v}: Pr[cov]={p_cov} < 1/2"


def verify_strongsim_dist(n, out, dist):
    """Verify exact Fraction distribution satisfies StrongSim (Pr[v in N^+[Q]] >= 1/2)."""
    assert sum(p for _, p in dist) == Fraction(1)
    for q, p in dist:
        assert p >= 0
        assert is_qk(n, out, q)
    cov1s = [cov1_mask(n, out, q) for q, _ in dist]
    for v in range(n):
        p_cov = sum(p for (q, p), c1 in zip(dist, cov1s) if (c1 >> v) & 1)
        assert p_cov >= Fraction(1, 2), f"v={v}: Pr[cov]={p_cov} < 1/2"


# ---------------------------------------------------------------------------
# Exact Fraction Simplex Solver for Tournament Lottery (Half-Diagonal)
# ---------------------------------------------------------------------------

def solve_exact_lp_max_t(A_rows):
    """
    Maximize t subject to:
      sum_j A_rows[i][j] * x_j - t >= 0  for all i
      sum_j x_j = 1, x_j >= 0, t free (we shift t >= 0 since A >= 0).
    Uses exact Fraction two-phase simplex.
    Returns (t_opt, x_opt).
    """
    m = len(A_rows)
    n_x = len(A_rows[0])
    # Convert to standard form: maximize t
    # Variables: x_0..x_{n_x-1}, t, s_0..s_{m-1} (surplus), a_0..a_m (artificial)
    # Constraints:
    #   row i (0..m-1): sum_j A[i][j] x_j - t - s_i + a_i = 0  (Wait: since rhs=0, a_i=0 is feasible!)
    # Actually even simpler: maximize t subject to -sum A[i][j] x_j + t <= 0, sum x_j = 1.
    # Put x_0 = 1 - sum_{j>=1} x_j? Better: standard Phase I + Phase II.
    # Let variables be: x_0..x_{n_x-1}, t, slack_0..slack_{m-1} (for -A x + t + slack = 0),
    # Wait: if we start at x_0 = 1, t = min_i A[i][0], slack_i = A[i][0] - t >= 0!
    # THAT GIVES AN IMMEDIATE PHASE-II BASIC FEASIBLE SOLUTION WITH ZERO ARTIFICIAL VARIABLES!
    # Eliminate x_0 = 1 - sum_{j=1}^{n_x-1} x_j:
    # Constraints (m+1 rows):
    #   row i (0..m-1): sum_{j=1}^{n_x-1} (A[i][0] - A[i][j]) x_j + t + s_i = A[i][0]
    #   row m:          sum_{j=1}^{n_x-1} x_j + s_m = 1  (where s_m = x_0 >= 0!)
    # Wait: make t basic by pivoting on the row i* with minimum A[i][0]!
    num_x_red = n_x - 1
    # Columns: x_1..x_{n_x-1} (num_x_red), t (1), s_0..s_{m-1} (m), s_m=x_0 (1)
    # Total vars = num_x_red + 1 + m + 1
    ncols = num_x_red + 1 + m + 1
    col_t = num_x_red
    col_s0 = num_x_red + 1
    col_x0 = num_x_red + 1 + m

    # Build tableau with m+1 constraint rows + 1 objective row (minimize -t, i.e., z - t = 0 => obj coeff of t is -1)
    tab = []
    for i in range(m):
        row = [Fraction(0)] * (ncols + 1)
        for j in range(1, n_x):
            row[j - 1] = Fraction(A_rows[i][0]) - Fraction(A_rows[i][j])
        row[col_t] = Fraction(1)
        row[col_s0 + i] = Fraction(1)
        row[ncols] = Fraction(A_rows[i][0])
        tab.append(row)
    # Row m: sum_{j>=1} x_j + x_0 = 1
    row_sum = [Fraction(0)] * (ncols + 1)
    for j in range(1, n_x):
        row_sum[j - 1] = Fraction(1)
    row_sum[col_x0] = Fraction(1)
    row_sum[ncols] = Fraction(1)
    tab.append(row_sum)

    # Objective row: maximize t => c = [0, ..., 0, -1, 0, ..., 0] (reduced costs; negative enters)
    obj = [Fraction(0)] * (ncols + 1)
    obj[col_t] = Fraction(-1)
    tab.append(obj)

    basis = [col_s0 + i for i in range(m)] + [col_x0]

    def pivot(pr, pc):
        pv = tab[pr][pc]
        tab[pr] = [v / pv for v in tab[pr]]
        for r in range(len(tab)):
            if r == pr:
                continue
            fac = tab[r][pc]
            if fac != 0:
                tab[r] = [tab[r][c] - fac * tab[pr][c] for c in range(ncols + 1)]
        basis[pr] = pc

    # Initial pivot: bring t into basis using row with minimum A[i][0]
    i_min = min(range(m), key=lambda i: tab[i][ncols])
    pivot(i_min, col_t)

    # Bland's rule simplex
    for _ in range(5000):
        # Find first column with negative reduced cost
        enter = -1
        for c in range(ncols):
            if tab[-1][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        # Ratio test (Bland's tie-break by smallest basis var index)
        leave = -1
        best_ratio = None
        for r in range(m + 1):
            a = tab[r][enter]
            if a > 0:
                ratio = tab[r][ncols] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded LP"
        pivot(leave, enter)

    vals = [Fraction(0)] * ncols
    for r, b in enumerate(basis):
        vals[b] = tab[r][ncols]
    x = [vals[col_x0]] + [vals[j] for j in range(num_x_red)]
    t_opt = vals[col_t]
    assert sum(x) == Fraction(1)
    assert all(v >= 0 for v in x)
    for i in range(m):
        lhs = sum(Fraction(A_rows[i][j]) * x[j] for j in range(n_x))
        assert lhs >= t_opt
    return t_opt, x


# ---------------------------------------------------------------------------
# Suite 1: Independent Audit of Lane 183
# ---------------------------------------------------------------------------

def suite1_audit_l183():
    print("=== Suite 1: Independent Audit of Lane 183 ===")

    # 1A. Run independent C++17 n=7 oriented SC enumerator
    here = os.path.dirname(os.path.abspath(__file__))
    bin_path = os.path.join(here, "exh_n7_ori_sc")
    src_path = os.path.join(here, "exh_n7_ori_sc.cpp")
    if not os.path.exists(bin_path):
        subprocess.run(["g++", "-O3", "-std=c++17", src_path, "-o", bin_path], check=True)
    proc = subprocess.run([bin_path], capture_output=True, text=True, check=True)
    out_lines = [line.strip() for line in proc.stdout.strip().splitlines()]
    assert "n=2 total_ori_classes=2 isolate_free=1" in out_lines
    assert "n=3 total_ori_classes=7 isolate_free=5" in out_lines
    assert "n=4 total_ori_classes=42 isolate_free=35" in out_lines
    assert "n=5 total_ori_classes=582 isolate_free=540" in out_lines
    assert "n=6 total_ori_classes=21480 isolate_free=20898" in out_lines
    summary = out_lines[-1]
    assert "n=7 SC extensions=4412129 (Delta^-<=3: 1990378) StrongP=4412128 nonStrongP=1 (P7=1, other=0)" in summary, summary
    print("  [PASS] 1A-i: Exhaustive n=7 ori SC (4,412,129 ext, 20,898 OEIS A001174 6v iso-free, P_7 unique non-SP)")

    # 1A-ii. Exact Fraction JointStrongSim(P_7) + non-Strong-P proof
    p7_out = [0] * 7
    for i in range(7):
        for s in (1, 2, 4):
            p7_out[i] |= (1 << ((i + s) % 7))
    p7_qks = all_qks(7, p7_out)
    assert sorted(p7_qks) == [1 << i for i in range(7)]
    for i in range(7):
        for j in range(i + 1, 7):
            assert cov1_mask(7, p7_out, 1 << i) | cov1_mask(7, p7_out, 1 << j) != 0x7F
    p7_dist = [(1 << i, Fraction(1, 7)) for i in range(7)]
    verify_jss_dist(7, p7_out, p7_dist)
    print("  [PASS] 1A-ii: Exact Fraction JointStrongSim(P_7) (Pr[in]=1/7, Pr[cov]=4/7) & 0 Strong-P pairs")

    # 1B. Exact Refutation of Strict Heavy-IS-Free B(I*)_hit and max(Phi_1QK, B(I*)_hit)
    w = [23, 446, 6, 597, 1, 12, 211, 1, 589, 502]
    out = [328, 649, 33, 288, 398, 17, 910, 4, 546, 45]
    n = 10
    full = (1 << n) - 1
    W = sum(w)
    assert W == 2388
    # Oriented & SC
    for i in range(n):
        assert not ((out[i] >> i) & 1)
        for j in range(n):
            if (out[i] >> j) & 1:
                assert not ((out[j] >> i) & 1)
    assert is_sc(n, out)
    inm = build_inm(n, out)
    adj = [out[i] | inm[i] | (1 << i) for i in range(n)]
    is2 = [(i, j) for i in range(n) for j in range(i + 1, n) if not ((adj[i] >> j) & 1)]
    is3 = [(i, j, k) for i, j in is2 for k in range(j + 1, n) if not (((adj[i] | adj[j]) >> k) & 1)]
    assert len(is2) > 0 and len(is3) == 0

    def wmask(m):
        return sum(w[i] for i in range(n) if (m >> i) & 1)

    margins = [wmask(out[i]) - w[i] for i in range(n)] + [
        wmask(out[i] | out[j]) - w[i] - w[j] for i, j in is2
    ]
    assert min(margins) == 4  # strictly positive!
    all_is = [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i, j in is2]
    all_is.sort(key=lambda m: -wmask(m))
    assert wmask(all_is[0]) > wmask(all_is[1])
    istar = all_is[0]
    assert istar == ((1 << 2) | (1 << 3))
    B = full & ~cov2_mask(n, out, istar)
    assert B == (1 << 7)
    qks = all_qks(n, out)
    qks_1 = [q for q in qks if bin(q).count("1") == 1]
    qks_b = [q for q in qks if q & B]
    assert len(qks) == 7 and len(qks_1) == 0 and len(qks_b) == 0
    phi_1 = Fraction(0, W)
    b_hit = Fraction(0, W)
    plain_wlqk = max(Fraction(wmask(cov1_mask(n, out, q)), W) for q in qks)
    assert max(phi_1, b_hit) == Fraction(0) < Fraction(1, 2)
    assert plain_wlqk == Fraction(1) >= Fraction(1, 2)
    print("  [PASS] 1B: Exact n=10 SC ori alpha=2 strict-HIS witness W10_L186_Zero: Phi_1QK=0, B(I*)_hit=0 (< 1/2), Plain WLQK=1")

    # 1C. Precision Catch on Lane 179 Theorem 2.2 (|C|=1 sink-deletion caveat)
    # 5-vertex SC digraph D_0: 0<->1, 0->2->4->0, 1->3->4->1
    d0_out = [
        (1 << 1) | (1 << 2),
        (1 << 0) | (1 << 3),
        (1 << 4),
        (1 << 4),
        (1 << 0) | (1 << 1),
    ]
    assert is_sc(5, d0_out)
    # mu_0 = 1/2 {0} + 1/2 {1} certifies bare WSQK(D_0) (Pr[in] <= 1/2)
    mu0 = [(1 << 0, Fraction(1, 2)), (1 << 1, Fraction(1, 2))]
    for q, _ in mu0:
        assert is_qk(5, d0_out, q)
    for v in range(5):
        assert sum(p for q, p in mu0 if (q >> v) & 1) <= Fraction(1, 2)
    # Yet Pr[4 in N^+[Q_0]] == 0!
    p_cov_4 = sum(p for q, p in mu0 if (cov1_mask(5, d0_out, q) >> 4) & 1)
    assert p_cov_4 == Fraction(0)
    # Attach sink z=5 with unique in-neighbor 4 (4 -> 5)
    d_out = list(d0_out) + [0]
    d_out[4] |= (1 << 5)
    # Lifting each Q_0 in supp(mu0) to D forces adding z=5 every time => Pr[z in Q] = 1 > 1/2!
    for q0, _ in mu0:
        assert not is_qk(6, d_out, q0)
        assert is_qk(6, d_out, q0 | (1 << 5))
    print("  [PASS] 1C: Verified L179 Thm 2.2 |C|=1 sink-deletion caveat on 5v SC D_0 (WSQK dist has Pr[4 in N^+]=0 => lifted Pr[z in Q]=1)")


# ---------------------------------------------------------------------------
# Suite 2: New Universal JointStrongSim Theorems
# ---------------------------------------------------------------------------

def half_diag_semicomplete_lottery(k, s_out):
    """Constructive exact Fraction proof of Theorem 2.1 (Half-Diagonal Semicomplete Lottery)."""
    full = (1 << k) - 1
    inm = build_inm(k, s_out)
    # Case 1: universal out-vertex u (N^+[u] = V)
    for u in range(k):
        if (s_out[u] | (1 << u)) == full:
            # Pick any in-neighbor v of u
            v = next(i for i in range(k) if (inm[u] >> i) & 1)
            p = [Fraction(0)] * k
            p[u] = Fraction(1, 2)
            p[v] = Fraction(1, 2)
            return p
    # Case 2: No universal out-vertex => arbitrary spanning tournament T is source-free
    t_out = [0] * k
    for u in range(k):
        for v in range(u + 1, k):
            if (s_out[u] >> v) & 1:
                t_out[u] |= (1 << v)
            else:
                assert (s_out[v] >> u) & 1, "not semicomplete"
                t_out[v] |= (1 << u)
    assert is_source_free(k, t_out)
    # Build half-diagonal matrix M_{j, i} = 1 if i->j, 1/2 if i==j, 0 else
    A = []
    for j in range(k):
        row = []
        for i in range(k):
            if i == j:
                row.append(Fraction(1, 2))
            elif (t_out[i] >> j) & 1:
                row.append(Fraction(1))
            else:
                row.append(Fraction(0))
        A.append(row)
    t_opt, p = solve_exact_lp_max_t(A)
    assert t_opt == Fraction(1, 2)
    return p


def compose_digraph(k, s_out, fibres):
    """Build lexicographic composition S[H_0, ..., H_{k-1}]."""
    offsets = []
    total = 0
    for n_i, _ in fibres:
        offsets.append(total)
        total += n_i
    out = [0] * total
    for i, (n_i, h_out) in enumerate(fibres):
        off_i = offsets[i]
        for u in range(n_i):
            for v in range(n_i):
                if (h_out[u] >> v) & 1:
                    out[off_i + u] |= (1 << (off_i + v))
        for j in range(k):
            if (s_out[i] >> j) & 1:
                off_j = offsets[j]
                n_j = fibres[j][0]
                block_j = ((1 << n_j) - 1) << off_j
                for u in range(n_i):
                    out[off_i + u] |= block_j
    return total, out, offsets


def suite2_universal_jss():
    print("=== Suite 2: New Universal JointStrongSim Theorems ===")
    rng = random.Random(186)

    # 2.1 Half-Diagonal Semicomplete Lottery on P_7 + 40 random source-free semicomplete (arb digons)
    p7_out = [0] * 7
    for i in range(7):
        for s in (1, 2, 4):
            p7_out[i] |= (1 << ((i + s) % 7))
    semicomp_tests = [(7, p7_out)]
    for trial in range(40):
        k = 2 + (trial % 7)  # 2..8
        while True:
            s_out = [0] * k
            for u in range(k):
                for v in range(u + 1, k):
                    r = rng.randrange(5)
                    if r < 2:
                        s_out[u] |= (1 << v)
                    elif r < 4:
                        s_out[v] |= (1 << u)
                    else:
                        s_out[u] |= (1 << v)
                        s_out[v] |= (1 << u)
            if is_source_free(k, s_out):
                semicomp_tests.append((k, s_out))
                break

    for k, s_out in semicomp_tests:
        p = half_diag_semicomplete_lottery(k, s_out)
        inm = build_inm(k, s_out)
        assert sum(p) == Fraction(1)
        for i in range(k):
            assert Fraction(0) <= p[i] <= Fraction(1, 2)
            if p[i] > 0:
                assert is_qk(k, s_out, 1 << i), "support vertex not a king!"
        for j in range(k):
            val = Fraction(1, 2) * p[j] + sum(p[i] for i in range(k) if (inm[j] >> i) & 1)
            assert val >= Fraction(1, 2)
    print(f"  [PASS] 2.1: Half-Diagonal Semicomplete Lottery verified in exact Fraction on {len(semicomp_tests)} instances (P_7 + 40 arb-digon)")

    # 2.2 Semicomplete Composition Closure (Theorem 2.2) & Quasi-Transitive Corollary (2.3)
    # Fibre library with exact StrongSim distributions (includes sources, sinks, digons, non-kernel C_3 & P_7!)
    c3_out = [1 << 1, 1 << 2, 1 << 0]
    c3_nu = [(1 << 0, Fraction(1, 3)), (1 << 1, Fraction(1, 3)), (1 << 2, Fraction(1, 3))]
    # Source + C_3 (non-SC, has source 0 -> {1,2,3}, C_3 on {1,2,3})
    src_c3_out = [(1 << 1) | (1 << 2) | (1 << 3), 1 << 2, 1 << 3, 1 << 1]
    src_c3_nu = [(1 << 0, Fraction(1))]
    # Disconnected C_3 U {3} (source 3 + C_3)
    disc_out = [1 << 1, 1 << 2, 1 << 0, 0]
    disc_nu = [((1 << 0) | (1 << 3), Fraction(1, 3)), ((1 << 1) | (1 << 3), Fraction(1, 3)), ((1 << 2) | (1 << 3), Fraction(1, 3))]
    # P_7 fibre
    p7_nu = [(1 << i, Fraction(1, 7)) for i in range(7)]
    # Single vertex
    v1_out = [0]
    v1_nu = [(1, Fraction(1))]
    # Digon + sink
    dig_sink_out = [(1 << 1) | (1 << 2), 1 << 0, 0]
    dig_sink_nu = [(1 << 0, Fraction(1, 2)), ((1 << 1) | (1 << 2), Fraction(1, 2))]

    fibre_pool = [
        (3, c3_out, c3_nu),
        (4, src_c3_out, src_c3_nu),
        (4, disc_out, disc_nu),
        (7, p7_out, p7_nu),
        (1, v1_out, v1_nu),
        (3, dig_sink_out, dig_sink_nu),
    ]
    for nf, fout, fnu in fibre_pool:
        verify_strongsim_dist(nf, fout, fnu)

    comp_checked = 0
    for k, s_out in semicomp_tests[:25]:
        chosen = [fibre_pool[rng.randrange(len(fibre_pool))] for _ in range(k)]
        fibres_only = [(nf, fout) for nf, fout, _ in chosen]
        N, comp_out, offsets = compose_digraph(k, s_out, fibres_only)
        p = half_diag_semicomplete_lottery(k, s_out)
        dist = []
        for i in range(k):
            if p[i] == 0:
                continue
            for q_i, prob_i in chosen[i][2]:
                dist.append((q_i << offsets[i], p[i] * prob_i))
        verify_jss_dist(N, comp_out, dist)
        comp_checked += 1
    print(f"  [PASS] 2.2 & 2.3: Semicomplete Composition Closure verified in exact Fraction on {comp_checked} compositions (up to n={N})")

    # 2.4 Kernel + Sub-Kernel Strong P & Kernel-Boost Lemma
    # (a) 6-vertex SC kernel-bearing C_3 + K_3 with 0 QKs disjoint from K:
    # H = C_3 on {0,1,2} (0->1->2->0), K = {3,4,5}, i->3+i, 3+i->(i+1)%3
    c3k3_out = [
        (1 << 1) | (1 << 3),
        (1 << 2) | (1 << 4),
        (1 << 0) | (1 << 5),
        (1 << 1),
        (1 << 2),
        (1 << 0),
    ]
    K6 = (1 << 3) | (1 << 4) | (1 << 5)
    assert is_sc(6, c3k3_out)
    assert is_indep(6, c3k3_out, K6) and cov1_mask(6, c3k3_out, K6) == 0x3F
    qks_c3k3 = all_qks(6, c3k3_out)
    assert all((q & K6) != 0 for q in qks_c3k3), "expected 0 QKs disjoint from K"
    # Kernel-Boost with alpha = 1/3, p = (1-2*1/3)/(2*(1-1/3)) = 1/4, 1-p = 3/4
    mu_prime = [
        ((1 << 0) | (1 << 4), Fraction(1, 3)),
        ((1 << 1) | (1 << 5), Fraction(1, 3)),
        ((1 << 2) | (1 << 3), Fraction(1, 3)),
    ]
    mu_boost = [(K6, Fraction(1, 4))] + [(q, Fraction(3, 4) * pr) for q, pr in mu_prime]
    verify_jss_dist(6, c3k3_out, mu_boost)

    # (b) 25 random Kernel + Sub-Kernel digraphs with induced P_7 (unbounded chi_vec >= 3!)
    for trial in range(25):
        # Build H = P_7 U {7} where 7 dominates P_7 (so {7} is an out-kernel of H, yet H contains P_7!)
        # Add K = {8, 9} with 8->7, 8->{0,1,2}, 9->{3,4,5,6} (so K is out-kernel of D)
        # and random arcs from H to K making K source-free
        n_ksk = 10
        d_out = [0] * n_ksk
        for i in range(7):
            for s in (1, 2, 4):
                d_out[i] |= (1 << ((i + s) % 7))
        d_out[7] = 0x7F  # 7 dominates P_7 => K'={7} is out-kernel of H=D-K
        d_out[8] = (1 << 7) | (1 << 0) | (1 << 1) | (1 << 2)
        d_out[9] = (1 << 3) | (1 << 4) | (1 << 5) | (1 << 6)
        # Source-free arcs H -> K
        u8 = rng.randrange(3, 7)
        u9 = rng.randrange(0, 3)
        d_out[u8] |= (1 << 8)
        d_out[u9] |= (1 << 9)
        K = (1 << 8) | (1 << 9)
        Kp = (1 << 7)
        assert is_source_free(n_ksk, d_out)
        assert is_indep(n_ksk, d_out, K) and cov1_mask(n_ksk, d_out, K) == (1 << n_ksk) - 1
        verify_jss_dist(n_ksk, d_out, [(K, Fraction(1, 2)), (Kp, Fraction(1, 2))])
    print("  [PASS] 2.4: Kernel-Boost Lemma (6v C_3+K_3, 0 disj QKs) & 25 Kernel+Sub-Kernel Strong P certs (chi_vec>=3)")

    # 2.5 Exact Refutation of 3-OKP 6-Permutation Backward-Lift Sufficiency on P_7
    # Partition A0={0,1,2}, A1={3,4,5}, A2={6} (each acyclic in P_7)
    A_part = [(1 << 0) | (1 << 1) | (1 << 2), (1 << 3) | (1 << 4) | (1 << 5), (1 << 6)]
    p7_inm = build_inm(7, p7_out)

    def acyclic_kernel(M):
        rem = M
        K = 0
        while rem:
            srcs = 0
            for u in range(7):
                if ((rem >> u) & 1) and (p7_inm[u] & rem) == 0:
                    srcs |= (1 << u)
            assert srcs != 0
            K |= srcs
            rem &= ~cov1_mask(7, p7_out, srcs)
        return K

    def two_okp_qk(M1, M2):
        K1 = acyclic_kernel(M1)
        K2 = acyclic_kernel(M2 & ~cov1_mask(7, p7_out, K1))
        out2 = 0
        for u in range(7):
            if (K2 >> u) & 1:
                out2 |= p7_out[u]
        return (K1 & ~out2) | K2

    perms = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
    q6 = set()
    for a, b, c in perms:
        K2 = acyclic_kernel(A_part[c])
        R = 0x7F & ~cov1_mask(7, p7_out, K2)
        QR = two_okp_qk(R & A_part[a], R & A_part[b])
        outR = 0
        for u in range(7):
            if (QR >> u) & 1:
                outR |= p7_out[u]
        Q = QR | (K2 & ~outR)
        assert is_qk(7, p7_out, Q)
        q6.add(Q)
    assert q6 == {1 << 2, 1 << 5, 1 << 6}
    # Exact Farkas dual on P = {1, 4, 5}, M = empty, uniform weights w(1)=w(4)=w(5)=1 (W=3):
    # Each Q in {{2}, {5}, {6}} covers AT MOST ONE of {1, 4, 5}:
    # N^+[2]={2,3,4,6} hits {4}; N^+[5]={5,6,0,2} hits {5}; N^+[6]={6,0,1,3} hits {1}.
    P_dual = (1 << 1) | (1 << 4) | (1 << 5)
    for q in q6:
        hits = bin(cov1_mask(7, p7_out, q) & P_dual).count("1")
        assert hits == 1  # 1/3 < 1/2!
    print("  [PASS] 2.5: Exact 3-OKP 6-Perm Backward-Lift refutation on P_7 (exact Farkas minimax = 1/3 < 1/2)")


# ---------------------------------------------------------------------------
# Suite 3: Target 3 Adversarial Kernel-Bearing P_7 + K_7 Exact Strong P Cert
# ---------------------------------------------------------------------------

def suite3_frontier():
    print("=== Suite 3: Adversarial Kernel-Bearing P_7 + K_7 (n=14) Exact Strong P ===")
    out = [0] * 14
    for i in range(7):
        for s in (1, 2, 4):
            out[i] |= (1 << ((i + s) % 7))
        k = 7 + i
        out[i] |= (1 << k)
        out[k] |= (1 << ((i + 1) % 7))
    K = ((1 << 14) - 1) ^ 0x7F
    assert is_sc(14, out)
    assert is_indep(14, out, K) and cov1_mask(14, out, K) == (1 << 14) - 1
    qks = all_qks(14, out)
    assert len(qks) == 113
    assert all((q & K) != 0 for q in qks), "expected 0 QKs disjoint from K"
    # Find an exact Strong P pair
    pair = None
    cov1s = [cov1_mask(14, out, q) for q in qks]
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i] & qks[j]) == 0 and (cov1s[i] | cov1s[j]) == (1 << 14) - 1:
                pair = (qks[i], qks[j])
                break
        if pair:
            break
    assert pair is not None
    verify_jss_dist(14, out, [(pair[0], Fraction(1, 2)), (pair[1], Fraction(1, 2))])
    print("  [PASS] 3: Exact Strong P cert on 14v SC P_7+K_7 (113 QKs, 0 disjoint from K)")


def main():
    suite1_audit_l183()
    suite2_universal_jss()
    suite3_frontier()
    print("ALL 3 SUITES PASSED (0 errors).")


if __name__ == "__main__":
    main()
