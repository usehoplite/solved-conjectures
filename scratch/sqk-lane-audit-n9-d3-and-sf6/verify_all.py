#!/usr/bin/env python3
"""Exact integer and fractions.Fraction verification for SQK Lane 158."""

from fractions import Fraction
import math
import random

# ---------------------------------------------------------------------------
# Exact Rational Simplex Solver for StrongSim beta(D):
# Maximize beta subject to:
#   sum_j p_j = 1, p_j >= 0,
#   for every v in V: sum_{j : v in N^+[Q_j]} p_j >= beta.
# Equivalently, minimize t = sum_j y_j subject to:
#   for every v in V: sum_{j : v in N^+[Q_j]} y_j >= 1, y_j >= 0,
# where beta = 1 / t and p_j = y_j / t.
# We solve via exact Fraction dual simplex / two-phase simplex on the small
# exact LP (n <= 10, |QKs| <= 60) and verify both primal and dual certificates!
# ---------------------------------------------------------------------------

def solve_strongsim_exact(n, out_masks):
    """Compute exact Fraction optimal StrongSim beta(D) with primal + dual certs."""
    full = (1 << n) - 1
    n1 = [0] * n
    n2 = [0] * n
    for i in range(n):
        n1[i] = (1 << i) | out_masks[i]
        r2 = n1[i]
        m = out_masks[i]
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            r2 |= out_masks[u]
        n2[i] = r2

    qks = []
    for mask in range(1, 1 << n):
        ind = True
        cov1 = 0
        cov2 = 0
        m = mask
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if out_masks[v] & mask:
                ind = False
                break
            cov1 |= n1[v]
            cov2 |= n2[v]
        if ind and cov2 == full:
            qks.append((mask, cov1))

    # Deduplicate by cov1 (keep one QK per distinct N^+[Q] for LP)
    cov_to_qk = {}
    for qm, c1 in qks:
        if c1 not in cov_to_qk:
            cov_to_qk[c1] = qm
    covs = sorted(cov_to_qk.keys())
    m_cols = len(covs)

    # Solve: max sum_v w_v subject to sum_{v in covs[j]} w_v <= 1 for all j, w_v >= 0.
    # By LP duality, max sum w_v = min sum y_j = 1 / beta!
    # Standard primal simplex for: max c^T w, A w <= b, w >= 0, b = 1 > 0!
    # Initial basic feasible solution: slacks s = 1 >= 0! Zero phase-1 needed!
    # Tableau: rows 0..m_cols-1 are constraints, row m_cols is objective (-c^T w + z = 0).
    # Columns: 0..n-1 are w_v, n..n+m_cols-1 are slacks s_j, last col is RHS.
    num_vars = n + m_cols
    tab = [[Fraction(0)] * (num_vars + 1) for _ in range(m_cols + 1)]
    for j, c1 in enumerate(covs):
        for v in range(n):
            if (c1 >> v) & 1:
                tab[j][v] = Fraction(1)
        tab[j][n + j] = Fraction(1)
        tab[j][num_vars] = Fraction(1)
    for v in range(n):
        tab[m_cols][v] = Fraction(-1)

    basis = [n + j for j in range(m_cols)]

    while True:
        # Bland's rule: smallest index col with negative reduced cost in obj row
        enter = -1
        for col in range(num_vars):
            if tab[m_cols][col] < 0:
                enter = col
                break
        if enter == -1:
            break
        # Ratio test (Bland's rule tie-break by smallest basis var)
        leave = -1
        best_ratio = None
        for r in range(m_cols):
            a = tab[r][enter]
            if a > 0:
                ratio = tab[r][num_vars] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded LP"
        piv = tab[leave][enter]
        row_l = tab[leave]
        for c in range(num_vars + 1):
            row_l[c] /= piv
        for r in range(m_cols + 1):
            if r == leave:
                continue
            factor = tab[r][enter]
            if factor != 0:
                row_r = tab[r]
                for c in range(num_vars + 1):
                    row_r[c] -= factor * row_l[c]
        basis[leave] = enter

    opt_t = tab[m_cols][num_vars]
    beta = Fraction(1, 1) / opt_t

    # Extract dual solution w_v (primal of our tableau) and primal QK weights y_j (dual of our tableau)
    w = [Fraction(0)] * n
    for r in range(m_cols):
        if basis[r] < n:
            w[basis[r]] = tab[r][num_vars]
    y = [tab[m_cols][n + j] for j in range(m_cols)]
    p = [yj / opt_t for yj in y]

    # Independently verify BOTH primal and dual feasibility and exact strong duality!
    assert sum(p) == Fraction(1)
    assert all(pj >= 0 for pj in p)
    for v in range(n):
        cov_v = sum(p[j] for j in range(m_cols) if (covs[j] >> v) & 1)
        assert cov_v >= beta
    assert all(wv >= 0 for wv in w)
    assert sum(w) == opt_t
    for j, c1 in enumerate(covs):
        wt_j = sum(w[v] for v in range(n) if (c1 >> v) & 1)
        assert wt_j <= Fraction(1)

    # Count 2-Disjoint-QK N^+-Cover pairs
    pairs = 0
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i][0] & qks[j][0]) == 0 and (qks[i][1] | qks[j][1]) == full:
                pairs += 1
    return beta, len(qks), pairs


def has_cycle_through(out, S, v):
    reach = out[v] & S
    frontier = reach
    while frontier:
        if (reach >> v) & 1:
            return True
        nxt = 0
        while frontier:
            u = (frontier & -frontier).bit_length() - 1
            frontier &= frontier - 1
            nxt |= out[u]
        nxt &= S & ~reach
        reach |= nxt
        frontier = nxt
    return bool((reach >> v) & 1)


def is_2_acyclic(out, Vm):
    verts = [i for i in range(len(out)) if (Vm >> i) & 1]
    k = len(verts)
    if k <= 2:
        return True
    def dfs(idx, c0, c1):
        if idx == k:
            return True
        v = verts[idx]
        nc0 = c0 | (1 << v)
        if not has_cycle_through(out, nc0, v) and dfs(idx + 1, nc0, c1):
            return True
        nc1 = c1 | (1 << v)
        if not has_cycle_through(out, nc1, v) and dfs(idx + 1, c0, nc1):
            return True
        return False
    return dfs(1, 1 << verts[0], 0)


def is_3_acyclic(out, n):
    def dfs(idx, c0, c1, c2):
        if idx == n:
            return True
        for ci, mask in enumerate((c0, c1, c2)):
            nm = mask | (1 << idx)
            if not has_cycle_through(out, nm, idx):
                args = [c0, c1, c2]
                args[ci] = nm
                if dfs(idx + 1, *args):
                    return True
        return False
    return dfs(1, 1, 0, 0)


def is_strongly_connected(out, n):
    full = (1 << n) - 1
    for s in range(n):
        reach = 1 << s
        frontier = reach
        while frontier:
            nxt = 0
            while frontier:
                u = (frontier & -frontier).bit_length() - 1
                frontier &= frontier - 1
                nxt |= out[u]
            nxt &= ~reach
            reach |= nxt
            frontier = nxt
        if reach != full:
            return False
    return True


# ===========================================================================
# SUITE 1: Target 1 — Audit of Lane 155 (n=9 Closure + Lane 151 Proof Repairs)
# ===========================================================================
print("=== Suite 1: Target 1 — Independent Audit of Lane 155 ===")

N9_CLASSES = [
    ("C1_0", [88, 168, 304, 196, 322, 385, 38, 21, 11]),
    ("C1_1", [88, 168, 304, 196, 386, 321, 22, 37, 11]),
    ("C1_2", [152, 104, 304, 324, 386, 81, 133, 14, 35]),
    ("C1_3", [296, 224, 138, 400, 35, 324, 13, 81, 22]),
    ("C1_4", [296, 112, 138, 400, 161, 324, 13, 67, 22]),
    ("C1_5", [104, 304, 386, 148, 161, 324, 14, 67, 25]),
    ("C1_6", [296, 112, 386, 148, 161, 324, 13, 67, 26]),
    ("C1_7", [272, 100, 88, 178, 416, 321, 137, 7, 14]),
    ("C1_8", [96, 12, 200, 304, 385, 212, 274, 11, 39]),
    ("C2_0", [126, 160, 264, 272, 260, 192, 130, 29, 99]),
]

betas_n9 = []
for name, out in N9_CLASSES:
    n = 9
    full = (1 << n) - 1
    # Oriented & Delta^- <= 3 & delta^-, delta^+ >= 2 & SC
    ins = [0] * n
    outs = [bin(x).count("1") for x in out]
    for u in range(n):
        assert not ((out[u] >> u) & 1)
        for v in range(n):
            if (out[u] >> v) & 1:
                assert not ((out[v] >> u) & 1), f"Digon in {name}"
                ins[v] += 1
    assert max(ins) <= 3 and min(ins) >= 2 and min(outs) >= 2
    assert is_strongly_connected(out, n)
    # Non-2-acyclic & 9-vertex-critical & 3-acyclic
    assert not is_2_acyclic(out, full)
    for v in range(n):
        assert is_2_acyclic(out, full ^ (1 << v)), f"Not 9-vertex-critical: {name}"
    assert is_3_acyclic(out, n)
    # 100% arc-critical
    m_arcs = sum(outs)
    arc_crit = 0
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                out2 = list(out)
                out2[u] ^= (1 << v)
                if is_2_acyclic(out2, full):
                    arc_crit += 1
    assert arc_crit == m_arcs, f"Not arc-critical: {name} {arc_crit}/{m_arcs}"
    # 2-Disjoint-QK N^+-Cover & exact Fraction StrongSim
    beta, qk_cnt, pair_cnt = solve_strongsim_exact(n, out)
    assert pair_cnt >= 1 and beta > Fraction(1, 2)
    betas_n9.append((name, m_arcs, sorted(ins), sorted(outs), qk_cnt, pair_cnt, beta))
    print(f"  [PASS] {name}: m={m_arcs}, arc_crit={arc_crit}/{m_arcs}, QKs={qk_cnt}, 2Cover_pairs={pair_cnt}, exact_beta={beta}")

min_beta_n9 = min(x[6] for x in betas_n9)
assert min_beta_n9 == Fraction(5, 7), f"Expected min_beta=5/7, got {min_beta_n9}"
print(f"  [PASS] All 10/10 9-vertex-critical oriented Delta^-<=3 classes verified: min_beta = {min_beta_n9} > 1/2.")

# Audit Lane 151 proof repairs (from Lane 155):
# (1) Extended half-circle on Circ(20, {2, 12, 5}) and Circ(20, {5, 1, 11})
for n_c, S_c in [(20, (2, 12, 5)), (20, (5, 1, 11))]:
    strict_hc = [u for u in range(1, n_c) if all(1 <= (u * s) % n_c <= (n_c - 1) // 2 for s in S_c)]
    ext_hc = [u for u in range(1, n_c) if all(1 <= (u * s) % n_c <= n_c // 2 for s in S_c)]
    assert len(strict_hc) == 0, f"Expected 0 strict HC for {(n_c, S_c)}"
    assert len(ext_hc) > 0, f"Expected >0 extended HC for {(n_c, S_c)}"
    # Verify extended half-circle gives a genuine 2-acyclic partition:
    # Color 0 = {x : (u*x) mod n < n//2}, Color 1 = {x : (u*x) mod n >= n//2}
    u0 = ext_hc[0]
    half = n_c // 2
    # In color 0: every arc increases (u0*x mod n) by in [1..half], so it CANNOT wrap back into [0..half-1]!
    # Wait: max vertex in color 0 is half-1, min step is 1, max step is half -> (half-1)+half = 2*half-1 < n!
    # So every arc within color 0 strictly increases (u0*x mod n) -> DAG!
    # In color 1 ([half..n-1]): min vertex is half, max is n-1; adding s in [1..half]:
    # if (u0*x mod n) + s < n, it strictly increases; if >= n, it wraps into [0..half-1] (color 0)!
    # So every arc within color 1 strictly increases (u0*x mod n) -> DAG!
    for s in S_c:
        step = (u0 * s) % n_c
        assert 1 <= step <= half
        for x in range(n_c):
            rx = (u0 * x) % n_c
            ry = (rx + step) % n_c
            if (rx < half) == (ry < half):
                assert ry > rx
print("  [PASS] Extended half-circle repair verified on Circ(20,{2,12,5}) & Circ(20,{5,1,11}) (0 strict, >0 ext, valid 2-acyclic).")

# (2) Case A r in {1, 2} repair on Circ(9900, {100, 67, 4967})
n_a, a_a, b_a, c_a = 9900, 100, 67, 4967
m_a = math.gcd(a_a, n_a)
q_a = n_a // m_a
# u0 * (a/m) = 1 mod q -> a/m = 1, so u0 = 1; for u = r + k*q (k=0..m-1), u*a = r*m mod n
for r_val, expected_hits in [(1, 0), (2, 49)]:
    hits = 0
    for k in range(m_a):
        u = (r_val + k * q_a) % n_a
        if all(1 <= (u * s) % n_a <= n_a // 2 for s in (a_a, b_a, c_a)):
            hits += 1
    assert hits == expected_hits, f"Expected {expected_hits} hits at r={r_val}, got {hits}"
print("  [PASS] Case A r in {1,2} repair verified on Circ(9900,{100,67,4967}): r=1 gives 0/100, r=2 gives 49/100.")

# (3) Even-g_x vanishing D_n(x, y) = 0 when 2|g_x, 2 not| g_y
def sgn_half(z, n_val):
    r = z % n_val
    if r == 0 or 2 * r == n_val:
        return 0
    return 1 if 2 * r < n_val else -1

for n_ev in [12, 18, 24, 30, 36]:
    for x in range(1, n_ev):
        if math.gcd(x, n_ev) % 2 != 0:
            continue
        for y in range(1, n_ev):
            if math.gcd(y, n_ev) % 2 == 0:
                continue
            D_xy = sum(sgn_half(u * x, n_ev) * sgn_half(u * y, n_ev) for u in range(n_ev))
            assert D_xy == 0
print("  [PASS] Even-g_x vanishing D_n(x,y) = 0 verified identically for all n in {12,18,24,30,36}.")


# ===========================================================================
# SUITE 2: Target 2 — Oriented SC Delta^- <= 3 Beyond n = 9
# ===========================================================================
print("\n=== Suite 2: Target 2 — Oriented SC Delta^- <= 3 Beyond n = 9 ===")

# (1) Universal superdigraph bound (n-4)*k <= n => k in {0, 1} for all n >= 9
for n_val in range(9, 200):
    assert 2 * (n_val - 4) > n_val
print("  [PASS] Superdigraph saturated-2 bound (n-4)k <= n => k in {0,1} verified for all n >= 9.")

# (2) Verify worst-case n=10 non-2-acyclic oriented SC Delta^-<=3 witness from probe_n10_d3_targeted
W10_D3 = [126, 672, 776, 272, 260, 192, 130, 541, 3, 97]
n10 = 10
full10 = (1 << n10) - 1
ins10 = [0] * n10
for u in range(n10):
    assert not ((W10_D3[u] >> u) & 1)
    for v in range(n10):
        if (W10_D3[u] >> v) & 1:
            assert not ((W10_D3[v] >> u) & 1)
            ins10[v] += 1
assert max(ins10) <= 3 and is_strongly_connected(W10_D3, n10)
assert not is_2_acyclic(W10_D3, full10)
assert is_3_acyclic(W10_D3, n10)
vc10 = all(is_2_acyclic(W10_D3, full10 ^ (1 << v)) for v in range(n10))
beta10, qk10, pairs10 = solve_strongsim_exact(n10, W10_D3)
assert pairs10 == 21 and beta10 > Fraction(1, 2)
print(f"  [PASS] n=10 witness W10_D3: Delta^-={max(ins10)}, SC, non-2-acyc, 10-vcrit={vc10}, 3-acyc=True, QKs={qk10}, 2Cover_pairs={pairs10}, exact_beta={beta10}.")


# ===========================================================================
# SUITE 3: Target 3 — General Odd Oriented SF Delta^- <= 6 Discharging & Sharpness
# ===========================================================================
print("\n=== Suite 3: Target 3 — General Odd Oriented SF Delta^- <= 6 ===")

# (1) Exact Fraction verification of Theorem 3.1 (General Out-Arc Discharging to L*)
# Check EVERY possible state (d_in, mu, is_v1, d_out) for d_in in 1..6, mu in 0..6, is_v1 in {0,1}
# subject to:
#   - d_out >= 1 (sink-free)
#   - if is_v1 == 0 and c(v) > 0, then d_out >= 2 (proved: d_out=1 & v in V0 => mu(v) <= 1 => c(v) < 0)
states_checked = 0
for d_in in range(1, 7):
    for mu in range(0, 7):
        for is_v1 in (0, 1):
            c = Fraction(mu - d_in - 2 - is_v1)
            min_dout = 2 if (is_v1 == 0 and c > 0) else 1
            for d_out in range(min_dout, 8):
                states_checked += 1
                # Outgoing charge per out-arc under Rule 1
                if c <= 0:
                    send_per_arc = Fraction(0)
                elif d_in in (1, 2):
                    send_per_arc = Fraction(1)
                elif d_in == 3 and is_v1 == 0:
                    send_per_arc = Fraction(1, 2)
                else:
                    assert False, f"Unexpected positive c at {(d_in, mu, is_v1)}"
                c1_send = c - d_out * send_per_arc
                in_Lstar = (d_in == 1 and mu == 6 and ((is_v1 == 1 and d_out == 1) or (is_v1 == 0 and d_out == 2)))
                if in_Lstar:
                    assert c1_send == Fraction(1)
                else:
                    assert c1_send <= Fraction(0), f"Positive non-L* state: {(d_in, mu, is_v1, d_out)} -> {c1_send}"

# Check receiver bounds for all (d_in, min_in_type, is_v1):
# min_in_type in {1 (in-nbr in W1), 2 (min in-nbr in W2), 3 (min in-nbr in W3 cap V0)}
for d_in in range(1, 7):
    for is_v1 in (0, 1):
        # Type 1 receiver (has in-neighbor in W1): mu <= 1, receives <= 1 per in-arc
        c_max_1 = Fraction(1 - d_in - 2 - is_v1) + d_in * Fraction(1)
        assert c_max_1 <= Fraction(-1)
        # Type 2 receiver (min in-neighbor in W2): mu <= 2, receives <= 1 per in-arc
        c_max_2 = Fraction(2 - d_in - 2 - is_v1) + d_in * Fraction(1)
        assert c_max_2 <= Fraction(0)
        # Type 3 receiver (min in-neighbor in W3 cap V0): mu <= 3, receives <= 1/2 per in-arc
        if d_in >= 2:
            c_max_3 = Fraction(3 - d_in - 2 - is_v1) + d_in * Fraction(1, 2)
            assert c_max_3 <= Fraction(0)
        else:
            # d_in == 1 (w in W1 with parent in W3 cap V0): c(w) = 3 - 1 - 2 - is_v1 = -is_v1.
            # If is_v1 == 1: -1 + 1/2 = -1/2 <= 0.
            # If is_v1 == 0: w in W1 cap V0 => d^+(w) >= 2 (wait: if d^+(w)=1 & w in V0 => mu(w)<=1, contradiction!)
            # So w forwards 1/4 along each of its >=2 out-arcs to B1 (still <= 1 per arc into B1!).
            assert Fraction(3 - 1 - 2 - 1) + Fraction(1, 2) <= Fraction(0)
            assert Fraction(3 - 1 - 2 - 0) + Fraction(1, 2) - 2 * Fraction(1, 4) == Fraction(0)
print(f"  [PASS] Theorem 3.1 exact Fraction discharging verified across {states_checked} sender states + all receiver states (zero residual outside L*).")

# (2) Verify Lane 155 hub-leaf cancellation & C5_2_hub_4leaves_prev + NEW sharpness family C_k_mu1 (k=5,7,9)
def build_ck_hub_leaves(k, L, leaf_shifts, hub_shifts=(1, 2)):
    n = k * (1 + L)
    out = [set() for _ in range(n)]
    for i in range(k):
        for sh in hub_shifts:
            out[i].add((i + sh) % k)
        for j in range(L):
            lf = k + i * L + j
            out[i].add(lf)
            out[lf].add((i + leaf_shifts[j]) % k)
    return n, out

def analyze_sf6(n, out):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            assert u != v and u not in out[v]
            in_adj[v].add(u)
    assert max(len(in_adj[v]) for v in range(n)) <= 6
    assert min(len(in_adj[v]) for v in range(n)) >= 1
    assert min(len(out[v]) for v in range(n)) >= 1
    v0v1_def = 0
    min_thm21 = 10**9
    cdom_siso_fails = 0
    cdom_all_iso_fails = 0
    parent_in_r0_leaves = 0
    v0_cnt = 0
    for v in range(n):
        Npv = out[v]
        rem = set(range(n)) - ({v} | Npv)
        Sv = {u for u in rem if in_adj[u].issubset(Npv)}
        jrem = set(rem)
        Q0, R0 = set(), set()
        while True:
            cand = [u for u in sorted(jrem) if len(in_adj[u] & jrem) == 0 and len(out[u] & jrem) > 0]
            if not cand:
                break
            q = cand[0]
            Q0.add(q)
            delset = ({q} | out[q]) & jrem
            R0 |= delset
            jrem -= delset
        Siso = {u for u in jrem if len(in_adj[u] & jrem) == 0 and u in Sv}
        Icov = {u for u in jrem if len(in_adj[u] & jrem) == 0 and u not in Sv}
        is_v1 = 1 if Q0 else 0
        if not is_v1:
            v0_cnt += 1
        v0v1_def += max(0, (len(Npv) + 2 + is_v1) - len(Sv))
        m21 = len(Siso) - (len(Npv) + 2 + (len(R0) - 2 * len(Q0)) + len(Icov))
        if m21 < min_thm21:
            min_thm21 = m21
        cov_siso = set().union(*(out[s] for s in Siso)) if Siso else set()
        cov_all = set().union(*(out[s] for s in (Siso | Icov))) if (Siso | Icov) else set()
        if Npv.issubset(cov_siso):
            cdom_siso_fails += 1
        if Npv.issubset(cov_all):
            cdom_all_iso_fails += 1
        if len(in_adj[v]) == 1:
            parent = next(iter(in_adj[v]))
            if parent in R0:
                parent_in_r0_leaves += 1
    return v0v1_def, min_thm21, cdom_siso_fails, cdom_all_iso_fails, parent_in_r0_leaves, v0_cnt

# Lane 149/155 C5_2_hub_4leaves_prev (hub shifts (1,2), leaf shifts (-1,-1,-1,-1) = (4,4,4,4))
n_p, out_p = build_ck_hub_leaves(5, 4, [4, 4, 4, 4], hub_shifts=(1, 2))
res_p = analyze_sf6(n_p, out_p)
assert res_p[0] == 0 and res_p[1] == -12 and res_p[4] == 20 and res_p[5] == 5
print(f"  [PASS] C5_2_hub_4leaves_prev (n=25): v0v1_def={res_p[0]}, min_thm21={res_p[1]}, parent_in_R0={res_p[4]}/20, |V0|={res_p[5]}.")

# NEW sharpness family C_k_mu1 (k=5, 7, 9): leaf shifts (3,3,3,3) -> h_{i+3} in S_{h_i} (W6 source!)
expected_min21 = {5: -12, 7: -18, 9: -26}
for k in (5, 7, 9):
    n_m, out_m = build_ck_hub_leaves(k, 4, [3, 3, 3, 3], hub_shifts=(1, 2))
    v0v1_def, min_thm21, cdom_siso, cdom_all, pr0, v0c = analyze_sf6(n_m, out_m)
    assert v0v1_def == 0, f"Expected v0v1_def=0 on C{k}_mu1"
    assert v0c == 0, f"Expected V0=empty on C{k}_mu1"
    assert cdom_siso == 0, f"Expected 0 S_iso-only Clean-Dom fails on C{k}_mu1"
    assert min_thm21 == expected_min21[k], f"Expected min_thm21={expected_min21[k]} on C{k}_mu1, got {min_thm21}"
    assert pr0 == 4 * k and cdom_all == 4 * k
    print(f"  [PASS] NEW C{k}_mu1 (n={n_m} odd, Delta^-=6): v0v1_def=0, |V0|=0, S_iso-CleanDom_fails=0, min_thm21={min_thm21}, parent_in_R0={pr0}/{4*k}, (S_iso|I_cov)-CleanDom_fails={cdom_all}/{4*k}.")

print("\nALL 3 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
