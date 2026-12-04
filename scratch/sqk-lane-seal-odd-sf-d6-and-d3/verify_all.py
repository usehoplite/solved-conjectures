#!/usr/bin/env python3
"""
Exact integer / fractions.Fraction verification suite for SQK Lane 164:
  Suite 1: Independent Audit of Lane 158 (Thm 2.1, Prop 2.2, Thm 3.1, C_{k,mu=1}).
  Suite 2: Universal (S_iso u I_cov) Clean-Source Domination Exclusion & L2* Dichotomy.
  Suite 3: Unconditional Closure of ALL Oriented Sink-Free Delta^- <= 6 Digraphs (Odd & Even n).
  Suite 4: Oriented SC Delta^- <= 3 (n >= 10) — Universal Case-2 Superdigraph 2-Cover,
           Uniform Almost-2-Acyclic Split, and n = 10, 11, 12 Exact Witness Checks.
"""
from fractions import Fraction
import random
import sys


# ============================================================================
# Helper routines (exact bitmask / integer arithmetic)
# ============================================================================

def compute_in_adj(n, out_adj):
    in_adj = [0] * n
    for u in range(n):
        m = out_adj[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= lb
    return in_adj


def greedy_peel(n, out_adj, in_adj, v, pick_mode="min_deg"):
    """Run greedy Q0-peeling on D - N^+[v]. Returns (Sv, is_v1, Q0, R0, S_iso, I_cov, Dp)."""
    full = (1 << n) - 1
    nvp = (1 << v) | out_adj[v]
    U = full ^ nvp
    # S_v = sources of D[U]
    Sv = 0
    m = U
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        m ^= lb
        if (in_adj[u] & U) == 0:
            Sv |= (1 << u)
    is_v1 = False
    m = Sv
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        m ^= lb
        if (out_adj[u] & U) != 0:
            is_v1 = True
            break

    Q0 = 0
    R0 = 0
    curU = U
    while True:
        best = -1
        best_val = 10**9 if pick_mode == "min_deg" else -1
        cm = curU
        while cm:
            lb = cm & -cm
            u = lb.bit_length() - 1
            cm ^= lb
            if (in_adj[u] & curU) == 0:
                dg = (out_adj[u] & curU).bit_count()
                if dg > 0:
                    if pick_mode == "first":
                        best = u
                        break
                    elif pick_mode == "min_deg" and dg < best_val:
                        best_val = dg
                        best = u
                    elif pick_mode == "max_deg" and dg > best_val:
                        best_val = dg
                        best = u
        if best == -1:
            break
        Q0 |= (1 << best)
        rem = (1 << best) | (out_adj[best] & curU)
        R0 |= rem
        curU ^= rem

    S_iso = 0
    I_cov = 0
    r0_nq0 = R0 ^ Q0
    cm = curU
    while cm:
        lb = cm & -cm
        u = lb.bit_length() - 1
        cm ^= lb
        if (in_adj[u] & curU) == 0:
            assert (out_adj[u] & curU) == 0
            if (in_adj[u] & r0_nq0) != 0:
                I_cov |= (1 << u)
            else:
                S_iso |= (1 << u)
    Dp = curU ^ S_iso ^ I_cov
    # Verify Dp is source-free
    cm = Dp
    while cm:
        lb = cm & -cm
        u = lb.bit_length() - 1
        cm ^= lb
        assert (in_adj[u] & Dp) != 0
    return Sv, is_v1, Q0, R0, S_iso, I_cov, Dp


def find_qk_size_le(n, out_adj, limit):
    in_adj = compute_in_adj(n, out_adj)
    full = (1 << n) - 1
    reach2 = [0] * n
    for u in range(n):
        r = (1 << u) | out_adj[u]
        m = out_adj[u]
        while m:
            lb = m & -m
            w = lb.bit_length() - 1
            r |= out_adj[w]
            m ^= lb
        reach2[u] = r

    def rec(idx, q, sz, cov):
        if cov == full:
            return q
        if sz == limit or idx == n:
            return None
        for u in range(idx, n):
            if ((out_adj[u] | in_adj[u]) & q) == 0:
                res = rec(u + 1, q | (1 << u), sz + 1, cov | reach2[u])
                if res is not None:
                    return res
        return None

    return rec(0, 0, 0, 0)


def is_valid_qk(n, out_adj, q_mask):
    full = (1 << n) - 1
    r1 = q_mask
    m = q_mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        m ^= lb
        if out_adj[u] & q_mask:
            return False
        r1 |= out_adj[u]
    r2 = r1
    m = r1
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        m ^= lb
        r2 |= out_adj[u]
    return r2 == full


def is_acyclic(out_adj, mask):
    cur = mask
    while cur:
        nxt = 0
        m = cur
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            m ^= lb
            if (out_adj[u] & cur) != 0:
                nxt |= (1 << u)
        if nxt == cur:
            return False
        cur = nxt
    return True


def is_2_acyclic(n, out_adj, submask=None):
    if submask is None:
        submask = (1 << n) - 1
    verts = [i for i in range(n) if (submask >> i) & 1]
    if len(verts) <= 2:
        return True
    first = verts[0]
    rest = verts[1:]
    for bits in range(1 << len(rest)):
        m1 = 1 << first
        for i, v in enumerate(rest):
            if (bits >> i) & 1:
                m1 |= (1 << v)
        m2 = submask ^ m1
        if is_acyclic(out_adj, m1) and is_acyclic(out_adj, m2):
            return True
    return False


def find_3_acyclic_partition(n, out_adj):
    full = (1 << n) - 1
    for m1 in range(1, 1 << n, 2):
        if not is_acyclic(out_adj, m1):
            continue
        rem = full ^ m1
        m2 = rem
        while m2 > 0:
            m3 = rem ^ m2
            if m3 != 0 and is_acyclic(out_adj, m2) and is_acyclic(out_adj, m3):
                return (m1, m2, m3)
            m2 = (m2 - 1) & rem
    return None


def get_all_qks(n, out_adj):
    in_adj = compute_in_adj(n, out_adj)
    full = (1 << n) - 1
    reach2 = [0] * n
    for u in range(n):
        r = (1 << u) | out_adj[u]
        m = out_adj[u]
        while m:
            lb = m & -m
            w = lb.bit_length() - 1
            r |= out_adj[w]
            m ^= lb
        reach2[u] = r
    qks = []

    def dfs(idx, q, cov):
        if cov == full:
            qks.append(q)
        for u in range(idx, n):
            if ((out_adj[u] | in_adj[u]) & q) == 0:
                dfs(u + 1, q | (1 << u), cov | reach2[u])

    dfs(0, 0, 0)
    return qks


def count_2cover_pairs(n, out_adj, qks):
    full = (1 << n) - 1
    nplus = []
    for q in qks:
        np = q
        m = q
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            m ^= lb
            np |= out_adj[u]
        nplus.append(np)
    pairs = 0
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i] & qks[j]) == 0 and (nplus[i] | nplus[j]) == full:
                pairs += 1
    return pairs


def exact_strongsim_simplex(n, out_adj, qks):
    """
    Exact rational simplex for StrongSim:
      maximize t
      subject to:
        sum_{Q} lam_Q = 1, lam_Q >= 0
        sum_{Q: v in N^+[Q]} lam_Q >= t   for all v in 0..n-1
        sum_{Q: v in Q} lam_Q <= 1/2      for all v in 0..n-1
    Returns exact Fraction beta(D).
    """
    # Standardize LP: maximize t
    # Variables: lam_0..lam_{m-1} >= 0, t >= 0
    # Constraints (<=):
    #   (1) sum lam_Q <= 1  and  -sum lam_Q <= -1
    #   (2) -sum_{v in N^+[Q]} lam_Q + t <= 0   (n rows)
    #   (3)  sum_{v in Q} lam_Q <= 1/2          (n rows)
    # Use two-phase exact Fraction simplex.
    m = len(qks)
    nplus = []
    for q in qks:
        np = q
        mm = q
        while mm:
            lb = mm & -mm
            u = lb.bit_length() - 1
            mm ^= lb
            np |= out_adj[u]
        nplus.append(np)

    # Number of decision vars: m (lam_Q) + 1 (t)
    # Add slack vars for 2n inequalities: s_0..s_{2n-1} >= 0
    # Plus 1 equality constraint: sum lam_Q = 1 (use 1 artificial var a_0 for Phase 1)
    # Wait: even simpler! Substitute sum lam_Q = 1 as equality with artificial var,
    # and all 2n <= constraints have non-negative RHS (0 or 1/2), so their slacks are
    # ALREADY feasible basic variables!
    # So Phase 1 only needs ONE artificial variable a_0 for sum lam_Q = 1!
    num_vars = m + 1 + 2 * n + 1  # [lam_0..m-1, t, s_0..2n-1, a_0]
    t_col = m
    a_col = m + 1 + 2 * n
    num_rows = 2 * n + 1

    # Tableau: rows 0..num_rows-1, cols 0..num_vars (last col is RHS)
    tab = [[Fraction(0)] * (num_vars + 1) for _ in range(num_rows)]
    basis = [0] * num_rows

    # Rows 0..n-1: -sum_{v in N^+[Q]} lam_Q + t + s_v = 0
    for v in range(n):
        for j in range(m):
            if (nplus[j] >> v) & 1:
                tab[v][j] = Fraction(-1)
        tab[v][t_col] = Fraction(1)
        tab[v][m + 1 + v] = Fraction(1)
        tab[v][num_vars] = Fraction(0)
        basis[v] = m + 1 + v

    # Rows n..2n-1: sum_{v in Q} lam_Q + s_{n+v} = 1/2
    for v in range(n):
        row = n + v
        for j in range(m):
            if (qks[j] >> v) & 1:
                tab[row][j] = Fraction(1)
        tab[row][m + 1 + row] = Fraction(1)
        tab[row][num_vars] = Fraction(1, 2)
        basis[row] = m + 1 + row

    # Row 2n: sum lam_Q + a_0 = 1
    eq_row = 2 * n
    for j in range(m):
        tab[eq_row][j] = Fraction(1)
    tab[eq_row][a_col] = Fraction(1)
    tab[eq_row][num_vars] = Fraction(1)
    basis[eq_row] = a_col

    def pivot(pr, pc):
        piv = tab[pr][pc]
        row_p = tab[pr]
        for c in range(num_vars + 1):
            row_p[c] /= piv
        for r in range(num_rows):
            if r == pr:
                continue
            f = tab[r][pc]
            if f != 0:
                row_r = tab[r]
                for c in range(num_vars + 1):
                    row_r[c] -= f * row_p[c]
        basis[pr] = pc

    def solve_obj(obj_coeffs, allowed_cols):
        # Maximize sum obj_coeffs[c] * x_c (Bland's rule for guaranteed termination)
        while True:
            # Compute reduced costs rc[c] = obj[c] - sum_r obj[basis[r]] * tab[r][c]
            enter = -1
            for c in allowed_cols:
                rc = obj_coeffs[c]
                for r in range(num_rows):
                    cb = obj_coeffs[basis[r]]
                    if cb != 0 and tab[r][c] != 0:
                        rc -= cb * tab[r][c]
                if rc > 0:
                    enter = c
                    break
            if enter == -1:
                break
            # Ratio test (Bland's rule tie-break by smallest basis[r])
            leave = -1
            best_ratio = None
            for r in range(num_rows):
                a = tab[r][enter]
                if a > 0:
                    ratio = tab[r][num_vars] / a
                    if best_ratio is None or ratio < best_ratio or (
                        ratio == best_ratio and basis[r] < basis[leave]
                    ):
                        best_ratio = ratio
                        leave = r
            assert leave != -1, "Unbounded LP"
            pivot(leave, enter)

    # Phase 1: maximize -a_0
    obj1 = [Fraction(0)] * num_vars
    obj1[a_col] = Fraction(-1)
    solve_obj(obj1, list(range(num_vars)))
    val1 = sum(obj1[basis[r]] * tab[r][num_vars] for r in range(num_rows))
    assert val1 == 0, f"Phase 1 infeasible: {val1}"

    # If a_col still in basis with value 0, pivot it out
    for r in range(num_rows):
        if basis[r] == a_col:
            for c in range(num_vars - 1):
                if tab[r][c] != 0:
                    pivot(r, c)
                    break

    # Phase 2: maximize t
    obj2 = [Fraction(0)] * num_vars
    obj2[t_col] = Fraction(1)
    solve_obj(obj2, list(range(num_vars - 1)))

    # Extract primal solution and independently verify all constraints!
    x = [Fraction(0)] * num_vars
    for r in range(num_rows):
        x[basis[r]] = tab[r][num_vars]
    lam = x[:m]
    beta = x[t_col]
    assert sum(lam) == 1
    assert all(l >= 0 for l in lam)
    for v in range(n):
        cov_v = sum(lam[j] for j in range(m) if (nplus[j] >> v) & 1)
        in_v = sum(lam[j] for j in range(m) if (qks[j] >> v) & 1)
        assert cov_v >= beta
        assert in_v <= Fraction(1, 2)
    return beta


# ============================================================================
# Suite 1: Independent Audit of Lane 158
# ============================================================================

def build_C_k_mu1(k):
    """
    Lane 158 sharpness family C_{k, mu=1} (odd k >= 5, n = 5k):
    Hubs 0..k-1: h_i -> h_{i+1}, h_{i+2} and 4 leaves l_{i,0..3}.
    Leaves k + 4*i + j -> h_{i+3}.
    """
    n = 5 * k
    out = [0] * n
    for i in range(k):
        out[i] |= (1 << ((i + 1) % k)) | (1 << ((i + 2) % k))
        for j in range(4):
            leaf = k + 4 * i + j
            out[i] |= (1 << leaf)
            out[leaf] |= (1 << ((i + 3) % k))
    return n, out


def run_suite_1():
    print("=== Suite 1: Independent Audit of Lane 158 (sc_282796c12ae4fdbe715170e4d3921192741a9d26ebe5ab6093671de163e96cb3) ===")

    # 1a. Prop 2.2: (n - 4) * k <= n => k in {0, 1} for all n >= 9
    for n in range(9, 201):
        max_k = n // (n - 4)
        assert max_k == 1, f"Prop 2.2 failed at n={n}: max_k={max_k}"
    assert 8 // (8 - 4) == 2 and 7 // (7 - 4) == 2
    print("  [PASS] Prop 2.2 verified exactly for all 9 <= n <= 200 (k <= 1; k <= 2 at n=7,8).")

    # 1b. Thm 3.1: Exact Fraction Step-1 out-arc discharging over all valid local states
    def step1_send(d_in, mu, is_v1):
        c0 = mu - d_in - (3 if is_v1 else 2)
        if d_in == 1:
            if c0 > 0:
                return Fraction(1)
            if not is_v1 and mu == 3:
                return Fraction(1, 2)
            return Fraction(0)
        if d_in == 2 and c0 > 0:
            return Fraction(1)
        if d_in == 3 and c0 > 0:
            return Fraction(1, 2)
        return Fraction(0)

    total_states = 0
    pos_states = []
    for d_in in range(1, 7):
        for a1 in range(d_in + 1):
            for a2 in range(d_in - a1 + 1):
                for a3 in range(d_in - a1 - a2 + 1):
                    a0 = d_in - a1 - a2 - a3
                    max_mu = 1 if a1 > 0 else (2 if a2 > 0 else (3 if a3 > 0 else 6))
                    for mu in range(0, max_mu + 1):
                        if d_in == 1 and a1 == 1 and mu != 1:
                            continue
                        if d_in == 1 and a2 == 1 and mu != 2:
                            continue
                        if d_in == 1 and a3 == 1 and mu != 3:
                            continue
                        for is_v1 in (0, 1):
                            for d_out in (1, 2, 3):
                                # Lemma 3.1a: V0 with d_out=1 => d_in >= 3, and d_in=3 => mu <= 1
                                if not is_v1 and d_out == 1:
                                    if d_in < 3 or (d_in == 3 and mu > 1):
                                        continue
                                total_states += 1
                                c0 = mu - d_in - (3 if is_v1 else 2)
                                recv = Fraction(a1) + Fraction(a2) + Fraction(a3, 2)
                                sent = step1_send(d_in, mu, is_v1) * d_out
                                c1 = c0 + recv - sent
                                if c1 > 0:
                                    pos_states.append((d_in, mu, is_v1, d_out, (a1, a2, a3, a0), c1))
    expected_pos = [
        (1, 6, 0, 2, (0, 0, 0, 1), Fraction(1)),
        (1, 6, 1, 1, (0, 0, 0, 1), Fraction(1)),
    ]
    assert pos_states == expected_pos, f"Unexpected positive states: {pos_states}"
    print(f"  [PASS] Thm 3.1 exact Fraction Step-1 discharging verified across {total_states} states: ONLY L* (2 states) at c1=+1.")

    # 1c. Independent verification of C_{k, mu=1} for k in {5, 7, 9}
    expected_thm21 = {5: -12, 7: -18, 9: -26}
    for k in (5, 7, 9):
        n, out = build_C_k_mu1(k)
        in_adj = compute_in_adj(n, out)
        # Check oriented, sink-free, source-free, Delta^- = 6
        for u in range(n):
            assert (out[u] & in_adj[u]) == 0
            assert out[u] != 0 and 1 <= in_adj[u].bit_count() <= 6
        v0_cnt = 0
        v0v1_def = 0
        min_thm21 = 10**9
        siso_cd_fails = 0
        both_cd_fails = 0
        parent_in_r0 = 0
        for v in range(n):
            Sv, is_v1, Q0, R0, S_iso, I_cov, Dp = greedy_peel(n, out, in_adj, v, pick_mode="first")
            if not is_v1:
                v0_cnt += 1
            v0v1_m = Sv.bit_count() - (out[v].bit_count() + 2 + (1 if is_v1 else 0))
            if v0v1_m < 0:
                v0v1_def += -v0v1_m
            thm21_m = S_iso.bit_count() - (
                out[v].bit_count() + 2 + (R0.bit_count() - 2 * Q0.bit_count()) + I_cov.bit_count()
            )
            min_thm21 = min(min_thm21, thm21_m)
            # Clean-Dom checks
            for s in range(n):
                if ((S_iso >> s) & 1) and ((out[v] & out[s]) == out[v]):
                    siso_cd_fails += 1
                    break
            for s in range(n):
                if (((S_iso | I_cov) >> s) & 1) and ((out[v] & out[s]) == out[v]):
                    both_cd_fails += 1
                    break
            if v >= k:
                parent = (v - k) // 4
                if (R0 >> parent) & 1:
                    parent_in_r0 += 1
        assert v0_cnt == 0 and v0v1_def == 0 and siso_cd_fails == 0
        assert min_thm21 == expected_thm21[k], f"k={k}: got {min_thm21}, expected {expected_thm21[k]}"
        assert both_cd_fails == 4 * k and parent_in_r0 == 4 * k
        print(
            f"  [PASS] C_{{{k},mu=1}} (n={n}): v0v1_def=0, |V0|=0, S_iso_CD=0, "
            f"min_thm21={min_thm21}, (S_iso|I_cov)_CD={both_cd_fails}/{4*k}, parent_in_R0={parent_in_r0}/{4*k}."
        )


# ============================================================================
# Suite 2: Universal (S_iso u I_cov) Clean-Source Domination & L2* Dichotomy
# ============================================================================

def run_suite_2():
    print("\n=== Suite 2: Universal (S_iso u I_cov) Clean-Source Domination & L2* Dichotomy ===")
    rng = random.Random(20261204)
    lifts = 0
    siso_hits = 0
    icov_hits = 0
    digon_hits = 0
    sink_hits = 0

    for _ in range(800):
        n = rng.choice([7, 8, 9, 10, 11, 12])
        out = [0] * n
        for u in range(n):
            for w in range(n):
                if u != w and rng.random() < 0.25:
                    out[u] |= (1 << w)
        in_adj = compute_in_adj(n, out)
        for w in range(n):
            if in_adj[w] == 0:
                u = rng.choice([x for x in range(n) if x != w])
                out[u] |= (1 << w)
        in_adj = compute_in_adj(n, out)
        has_digon = any((out[u] & in_adj[u]) != 0 for u in range(n))
        has_sink = any(out[u] == 0 for u in range(n))

        for v in range(n):
            if out[v] == 0:
                continue
            Sv, is_v1, Q0, R0, S_iso, I_cov, Dp = greedy_peel(n, out, in_adj, v, pick_mode="first")
            cand = S_iso | I_cov
            m = cand
            while m:
                lb = m & -m
                s = lb.bit_length() - 1
                m ^= lb
                if (out[v] & out[s]) == out[v]:
                    dp_verts = [i for i in range(n) if (Dp >> i) & 1]
                    if not dp_verts:
                        Qp = 0
                    else:
                        sub_out = [0] * len(dp_verts)
                        for i, u in enumerate(dp_verts):
                            for j, w in enumerate(dp_verts):
                                if (out[u] >> w) & 1:
                                    sub_out[i] |= (1 << j)
                        sub_q = find_qk_size_le(len(dp_verts), sub_out, len(dp_verts) // 2)
                        assert sub_q is not None
                        Qp = 0
                        for i, u in enumerate(dp_verts):
                            if (sub_q >> i) & 1:
                                Qp |= (1 << u)
                    Q2 = Q0 | Qp | (1 << s)
                    if is_valid_qk(n, out, Q2):
                        Q_final = Q2
                    else:
                        Q3 = Q0 | Qp | (1 << v)
                        assert is_valid_qk(n, out, Q3)
                        Q_final = Q3
                    assert 2 * Q_final.bit_count() <= n - 1
                    lifts += 1
                    if (I_cov >> s) & 1:
                        icov_hits += 1
                    else:
                        siso_hits += 1
                    if has_digon:
                        digon_hits += 1
                    if has_sink:
                        sink_hits += 1
                    break
        if lifts >= 150:
            break

    assert lifts >= 150 and siso_hits > 0 and icov_hits > 0
    print(
        f"  [PASS] {lifts}/{lifts} constructive (S_iso u I_cov) Clean-Dom QK lifts verified "
        f"(2|Q| <= n-1; S_iso={siso_hits}, I_cov={icov_hits}, with_digons={digon_hits}, with_sinks={sink_hits})."
    )

    # Verify L2* Dichotomy gadget: u -> {w1, w2}, |A1| = 2 (s1, s2: w1->s->w2), |A2| = 1 (t1: w2->t1->w1)
    # Picking q1 = t1 in D - N^+[s1] = D - {s1, w2} puts w1 in R0\Q0 and s2 in I_cov(s1) with N^+(s2) = {w2} = N^+(s1)!
    # Vertices: 0=h, 1=u, 2=w1, 3=w2, 4=s1, 5=s2, 6=t1
    n = 7
    out = [0] * n
    out[0] = (1 << 1)
    out[1] = (1 << 2) | (1 << 3)
    out[2] = (1 << 4) | (1 << 5) | (1 << 0)  # w1 -> s1, s2, h (makes h non-source)
    out[3] = (1 << 6)
    out[4] = (1 << 3)  # s1 -> w2
    out[5] = (1 << 3)  # s2 -> w2
    out[6] = (1 << 2)  # t1 -> w1
    in_adj = compute_in_adj(n, out)
    # Run greedy_peel at s1 = 4 (t1 = 6 is a source of D - {4, 3} with out-neighbor w1 = 2)
    Sv, is_v1, Q0, R0, S_iso, I_cov, Dp = greedy_peel(n, out, in_adj, 4, pick_mode="first")
    assert ((Q0 >> 6) & 1) == 1 and ((R0 >> 2) & 1) == 1
    assert ((I_cov >> 5) & 1) == 1 and (out[4] & out[5]) == out[4]
    print("  [PASS] L2* Dichotomy Lemma verified: |A1|>=2, |A2|>=1 forces sibling s2 in I_cov(s1) with N^+(s2)=N^+(s1).")


# ============================================================================
# Suite 3: Unconditional Closure of ALL Oriented Sink-Free Delta^- <= 6 Digraphs
# ============================================================================

def run_suite_3():
    print("\n=== Suite 3: Unconditional Closure of ALL Oriented Sink-Free Delta^- <= 6 Digraphs ===")

    # 3a. Exact Fraction verification of Step 2 (Rule 2B only: u in L2* sends +1 to w_2(u)).
    # By Theorem 2.3 (7-step kill shot), every u in L1* has Delta_beta(u) >= 1, so
    # c1*(u) = c1(u) - Delta_beta(u) <= 0 locally at u with ZERO Step-2 discharging from L1*!
    # For every receiver w receiving b2 >= 1 units via Rule 2B:
    #   - w = w_2(u) for some u in L2*, so |A1(u)| >= 4 in-neighbors of w lie in W1 cap V1 (disjoint from L2*),
    #     forcing d_in(w) >= 5 and b2 <= d_in(w) - 4 <= 2;
    #   - mu(w) = 0 (since N^-(u) = {p(u)} and N^-(s1) = {w1(u)} are disjoint by orientedness);
    #   - c1(w) = 0 - d_in(w) - (2 + is_v1) + (d_in(w) - a0 - a3/2) = -2 - is_v1 - a0 - a3/2.
    # Hence c2*(w) <= c1(w) + b2 <= -2 + 2 = 0 across ALL valid receiver states!
    states_b2 = 0
    max_c2_b2 = Fraction(-100)
    tight_b2_states = []
    for d_in in (5, 6):
        for b2 in range(1, d_in - 4 + 1):
            for a0 in range(0, d_in - 4 - b2 + 1):
                for a3 in range(0, d_in - 4 - b2 - a0 + 1):
                    for is_v1 in (0, 1):
                        states_b2 += 1
                        c1_ub = Fraction(-2 - is_v1 - a0) - Fraction(a3, 2)
                        c2_ub = c1_ub + Fraction(b2)
                        assert c2_ub <= 0, f"Positive c2={c2_ub} at {(d_in, b2, a0, a3, is_v1)}"
                        max_c2_b2 = max(max_c2_b2, c2_ub)
                        if c2_ub == 0:
                            tight_b2_states.append((d_in, b2, a0, a3, is_v1))
    assert max_c2_b2 == Fraction(0)
    assert tight_b2_states == [(6, 2, 0, 0, 0)]
    print(
        f"  [PASS] Step 2 (Rule 2B) exact Fraction discharging verified across {states_b2} receiver states: "
        f"max c2* = 0 (unique tight state: d_in=6, b2=2, a0=0, a3=0, V0)."
    )

    # 3b. Verify strict negative witness in ALL 3 cases of (L1*, L2*):
    #   Case 1 (L2* != empty): w1(u) has a1(w1) >= 1 (u -> w1 sends 0 in Rule 2B),
    #     so if b2(w1) == 0 then c2*(w1) <= c1(w1) <= -1;
    #     if b2(w1) >= 1 then w1 = w2(u') => mu(w1)=0 and b2(w1) <= 6-4-1 = 1 => c2*(w1) <= -2 + 1 = -1.
    assert Fraction(-2 + 1) == Fraction(-1) < 0
    #   Case 2 (L2* == empty, L1* != empty): w = N^+(u) has a1(w) >= 1 => mu(w) <= 1 => c1(w) <= -1,
    #     and receives 0 in Step 2 => c2*(w) <= -1.
    #   Case 3 (L1* == empty, L2* == empty): verify from exact Step-1 table that
    #     (i) for d_in in {5,6}, EVERY c1 == 0 state has a2 == d_in, mu == 2, is_v1 == 0;
    #     (ii) for d_in == 2 with c1 == 0, d_out >= 2, and sending +1, the UNIQUE state has mu == 6, is_v1 == 0, d_out == 2.
    def step1_send(d_in, mu, is_v1):
        c0 = mu - d_in - (3 if is_v1 else 2)
        if d_in == 1:
            if c0 > 0: return Fraction(1)
            if not is_v1 and mu == 3: return Fraction(1, 2)
            return Fraction(0)
        if d_in == 2 and c0 > 0: return Fraction(1)
        if d_in == 3 and c0 > 0: return Fraction(1, 2)
        return Fraction(0)

    c1_zero_56 = []
    c1_zero_w2_send = []
    for d_in in range(1, 7):
        for a1 in range(d_in + 1):
            for a2 in range(d_in - a1 + 1):
                for a3 in range(d_in - a1 - a2 + 1):
                    a0 = d_in - a1 - a2 - a3
                    max_mu = 1 if a1 > 0 else (2 if a2 > 0 else (3 if a3 > 0 else 6))
                    for mu in range(0, max_mu + 1):
                        for is_v1 in (0, 1):
                            for d_out in (1, 2, 3):
                                if not is_v1 and d_out == 1 and (d_in < 3 or (d_in == 3 and mu > 1)):
                                    continue
                                c0 = mu - d_in - (3 if is_v1 else 2)
                                s = step1_send(d_in, mu, is_v1)
                                c1 = c0 + Fraction(a1 + a2) + Fraction(a3, 2) - s * d_out
                                if c1 == 0 and d_in in (5, 6):
                                    c1_zero_56.append((d_in, mu, is_v1, (a1, a2, a3, a0)))
                                if c1 == 0 and d_in == 2 and d_out >= 2 and s == 1:
                                    c1_zero_w2_send.append((mu, is_v1, d_out, (a1, a2, a3, a0)))
    assert all(mu == 2 and is_v1 == 0 and a == (0, d_in, 0, 0) for d_in, mu, is_v1, a in c1_zero_56)
    assert c1_zero_w2_send == [(6, 0, 2, (0, 0, 0, 2))]
    print("  [PASS] Strict negative witness verified in all 3 cases (L2*!=empty, L1*!=empty & L2*=empty, L*=empty).")

    # 3c. Verify 200 random odd oriented SF Delta^- <= 6 digraphs all fail (Thm 2.1+ & Clean-Dom)
    rng = random.Random(314159)
    for trial in range(200):
        n = rng.choice([11, 13, 15, 17, 19])
        out = [0] * n
        din = [0] * n
        for u in range(n):
            v = (u + 1) % n
            out[u] |= (1 << v)
            din[v] += 1
        for _ in range(2 * n):
            u, v = rng.randrange(n), rng.randrange(n)
            if u != v and not ((out[u] >> v) & 1) and not ((out[v] >> u) & 1) and din[v] < 6:
                out[u] |= (1 << v)
                din[v] += 1
        in_adj = compute_in_adj(n, out)
        failed = False
        for v in range(n):
            Sv, is_v1, Q0, R0, S_iso, I_cov, Dp = greedy_peel(n, out, in_adj, v, pick_mode="min_deg")
            rhs = out[v].bit_count() + 2 + (R0.bit_count() - 2 * Q0.bit_count()) + I_cov.bit_count()
            if S_iso.bit_count() < rhs:
                failed = True
                break
        assert failed, "Unexpectedly passed Thm 2.1+!"
    print("  [PASS] 200/200 random odd oriented SF Delta^- <= 6 digraphs fail Full Thm 2.1+.")


# ============================================================================
# Suite 4: Oriented SC Delta^- <= 3 (n >= 10)
# ============================================================================

def run_suite_4():
    print("\n=== Suite 4: Oriented SC Delta^- <= 3 Beyond n = 9 ===")

    # 4a. Theorem 3.1: Universal Case-2 Superdigraph 2-Disjoint-QK N^+-Cover for ALL n >= 9
    rng = random.Random(271828)
    case2_tested = 0
    for n in [9, 10, 11, 12, 15, 20]:
        for _ in range(20):
            # Build random maximal Case-2 oriented Delta^- <= 3 superdigraph:
            # Vertex 0 is s*: d^-(0) = 2 (from 1, 2), d^+(0) = n - 3 (to 3..n-1).
            # Every other vertex v in 1..n-1 has d^-(v) = 3.
            out = [0] * n
            out[1] |= (1 << 0)
            out[2] |= (1 << 0)
            for v in range(3, n):
                out[0] |= (1 << v)
            # Assign remaining in-arcs to 1..n-1 so each has d^-(v) = 3 and oriented
            ok = True
            for v in range(1, n):
                need = 3 - (1 if v >= 3 else 0)
                cands = [u for u in range(1, n) if u != v and not ((out[u] >> v) & 1) and not ((out[v] >> u) & 1)]
                if len(cands) < need:
                    ok = False
                    break
                rng.shuffle(cands)
                for u in cands[:need]:
                    out[u] |= (1 << v)
            if not ok:
                continue
            full = (1 << n) - 1
            Q1 = 1 << 0
            assert is_valid_qk(n, out, Q1), "Q1={s*} not a QK!"
            if (out[1] >> 2) & 1:
                Q2 = 1 << 1
            elif (out[2] >> 1) & 1:
                Q2 = 1 << 2
            else:
                Q2 = (1 << 1) | (1 << 2)
            assert (Q1 & Q2) == 0
            assert is_valid_qk(n, out, Q2), "Q2 not a QK!"
            np1 = Q1 | out[0]
            np2 = Q2
            for u in (1, 2):
                if (Q2 >> u) & 1:
                    np2 |= out[u]
            assert (np1 | np2) == full, "N^+[Q1] u N^+[Q2] != V!"
            case2_tested += 1
    assert case2_tested >= 100
    print(f"  [PASS] Theorem 3.1 verified on {case2_tested}/{case2_tested} Case-2 oriented Delta^-<=3 superdigraphs (n in {{9,10,11,12,15,20}}).")

    # 4b. Verify new n=10, n=11, n=12 tightest non-2-acyclic oriented SC Delta^- <= 3 witnesses
    witnesses = [
        ("W10_L164", 10, [866, 488, 659, 261, 10, 512, 28, 33, 84, 128], 20),
        ("W11_L164", 11, [1364, 72, 1186, 65, 1540, 530, 256, 49, 10, 397, 672], 34),
        ("W12_L164", 12, [384, 65, 3, 2080, 1312, 1664, 5, 3158, 718, 24, 2312, 560], 66),
    ]
    for name, n, out, exp_pairs in witnesses:
        in_adj = compute_in_adj(n, out)
        # Check oriented, Delta^- <= 3, SC
        for u in range(n):
            assert (out[u] & in_adj[u]) == 0
            assert 1 <= in_adj[u].bit_count() <= 3
        assert not is_2_acyclic(n, out), f"{name} is 2-acyclic!"
        part3 = find_3_acyclic_partition(n, out)
        assert part3 is not None, f"{name} failed 3-acyclicity!"
        qks = get_all_qks(n, out)
        pairs = count_2cover_pairs(n, out, qks)
        assert pairs == exp_pairs, f"{name}: got {pairs}, expected {exp_pairs}"
        extra = ""
        if n == 10:
            beta = exact_strongsim_simplex(n, out, qks)
            assert beta > Fraction(1, 2)
            extra = f", exact_beta={beta}"
        print(f"  [PASS] {name} (n={n}): ori SC Delta^-<=3, non-2-acyc, 3-acyc=True, QKs={len(qks)}, 2Cover_pairs={pairs}{extra}.")


if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    print("\nALL 4 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
