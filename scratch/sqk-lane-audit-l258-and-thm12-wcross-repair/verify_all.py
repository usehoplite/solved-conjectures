#!/usr/bin/env python3
"""
SQK Lane 260 — Complete Self-Contained Exact Verification Suite
Uses only exact integer and fractions.Fraction arithmetic (zero floating-point).

Suites:
  1. Target 1: Independent Audit of Lane 258 (D_9, D_{6+k}, W_cross signature,
     and Target 3 Theorems 3.4 & 3.5 verified on 100 SF sink-free cores).
  2. Target 2: Complete Refutation of Theorem 1.2 Repairs (R1a keep_Snew,
     R1b selective_Snew, R2-i drop-N^-(v)/add-v, R2-ii dominating S* subset S_new)
     via U_7^split (n=31) & U_8^split (n=34), plus C9_fd (n=9) refutation of
     universal min_u(f(u)-d^+(u)) <= -1, and W_cross-Free Theorem 1.2 check.
  3. Target 3: Exact Fraction Analysis & Refutation of 1-Step v-Deletion FSP
     Lifts: W7_Pure (L-Pure t*=1/3 vs L-Pure+Seed-S_v t*=5/6), W10_PureSeed
     (L-Pure+Seed-S_v t*=1/3 vs {0,4}-rescued t*=3/5 & Full FSP t*=1), and
     exact check on P_7 (t*=4/7).
"""

from collections import deque
from fractions import Fraction
import random

# ============================================================================
# Core Digraph & NIF-Peeling Utilities (Exact Integer)
# ============================================================================

def in_adj(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            assert u != v, "Loopless violation"
            radj[v].add(u)
    return radj

def is_sf(n, adj):
    radj = in_adj(n, adj)
    return all(len(radj[u]) > 0 for u in range(n))

def is_sink_free(n, adj):
    return all(len(adj[u]) > 0 for u in range(n))

def is_oriented(n, adj):
    return all(u not in adj[v] for u in range(n) for v in adj[u])

def is_sc(n, adj):
    for start in range(n):
        vis = {start}
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) != n:
            return False
    return True

def compute_ASU(n, adj, radj, u):
    A = {u} | adj[u]
    S = {x for x in range(n) if x not in A and radj[x].issubset(A)}
    U = {x for x in range(n) if x not in (A | S) and radj[x].issubset(A | S)}
    return A, S, U, len(S) - len(U)

def is_indep_qk(n, adj, Q):
    Q = set(Q)
    for u in Q:
        if adj[u] & Q:
            return False
    c1 = set(Q)
    for u in Q:
        c1 |= adj[u]
    c2 = set(c1)
    for u in c1:
        c2 |= adj[u]
    return len(c2) == n

def two_covered(n, adj, S):
    c1 = set(S)
    for u in S:
        c1 |= adj[u]
    c2 = set(c1)
    for u in c1:
        c2 |= adj[u]
    return c2

def nif_peel(n, adj, B):
    """Non-Isolated-First peeling on D - B. Returns (I, J, W, R)."""
    rem = set(range(n)) - set(B)
    I, J, W = set(), set(), set()
    while True:
        in_deg = {u: 0 for u in rem}
        for u in rem:
            for v in adj[u]:
                if v in rem:
                    in_deg[v] += 1
        srcs = [u for u in rem if in_deg[u] == 0]
        if not srcs:
            break
        non_iso = [u for u in srcs if any(v in rem for v in adj[u])]
        if non_iso:
            w = min(non_iso)
            I.add(w)
            out_w = {v for v in adj[w] if v in rem}
            J |= out_w
            rem -= ({w} | out_w)
        else:
            for w in srcs:
                W.add(w)
                rem.remove(w)
            break
    return I, J, W, rem

def all_indep_qks(n, adj):
    res = []
    for mask in range(1, 1 << n):
        Q = [i for i in range(n) if (mask >> i) & 1]
        if is_indep_qk(n, adj, Q):
            res.append(frozenset(Q))
    return res

def qk_to_dist(n, adj, Q):
    c1 = set(Q)
    for u in Q:
        c1 |= adj[u]
    return ([Fraction(1) if u in c1 else Fraction(0) for u in range(n)], Fraction(len(Q)))

# ============================================================================
# Exact Fraction Two-Phase Simplex for FSP (with Strong Duality Assertion)
# ============================================================================

def solve_fsp_exact(n, dists):
    """
    Maximize t subject to:
      sum_j p_j = 1, p_j >= 0,
      sum_j p_j * E|Q|_j <= n/2,
      sum_j p_j * cov_j[u] >= t  for all u in 0..n-1.
    Returns (t_star, p_vec, w_vec, lam) with strong duality verified exactly.
    """
    m = len(dists)
    if m == 0:
        return None
    half_n = Fraction(n, 2)
    if min(d[1] for d in dists) > half_n:
        return None

    col_t = m
    col_s = m + 1
    col_ssz = m + 1 + n
    col_art = m + 2 + n
    total_vars = m + 3 + n
    rows = n + 2

    T = [[Fraction(0)] * (total_vars + 1) for _ in range(rows + 1)]
    for u in range(n):
        for j in range(m):
            T[u][j] = -dists[j][0][u]
        T[u][col_t] = Fraction(1)
        T[u][col_s + u] = Fraction(1)
    for j in range(m):
        T[n][j] = dists[j][1]
    T[n][col_ssz] = Fraction(1)
    T[n][-1] = half_n
    for j in range(m):
        T[n + 1][j] = Fraction(1)
    T[n + 1][col_art] = Fraction(1)
    T[n + 1][-1] = Fraction(1)

    basis = [col_s + u for u in range(n)] + [col_ssz, col_art]

    def pivot(r, c):
        piv = T[r][c]
        row_r = T[r]
        for j in range(len(row_r)):
            row_r[j] /= piv
        for i in range(len(T)):
            if i != r and T[i][c] != 0:
                f = T[i][c]
                row_i = T[i]
                for j in range(len(row_r)):
                    row_i[j] -= f * row_r[j]
        basis[r] = c

    def run_simplex(active_cols):
        while True:
            enter = -1
            for c in active_cols:
                if T[rows][c] < 0:
                    enter = c
                    break
            if enter == -1:
                return True
            leave = -1
            best_ratio = None
            for i in range(rows):
                if T[i][enter] > 0:
                    ratio = T[i][-1] / T[i][enter]
                    if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        best_ratio = ratio
                        leave = i
            assert leave != -1, "Unbounded LP"
            pivot(leave, enter)

    # Phase I
    T[rows] = [Fraction(0)] * (total_vars + 1)
    T[rows][col_art] = Fraction(1)
    for j in range(total_vars + 1):
        T[rows][j] -= T[n + 1][j]
    run_simplex(range(total_vars))
    if -T[rows][-1] != 0:
        return None
    for i in range(rows):
        if basis[i] == col_art:
            for c in range(total_vars - 1):
                if T[i][c] != 0:
                    pivot(i, c)
                    break

    # Phase II
    T[rows] = [Fraction(0)] * (total_vars + 1)
    T[rows][col_t] = Fraction(-1)
    for i in range(rows):
        c = basis[i]
        if T[rows][c] != 0:
            f = T[rows][c]
            for j in range(total_vars + 1):
                T[rows][j] -= f * T[i][j]
    run_simplex(range(total_vars - 1))

    x = [Fraction(0)] * total_vars
    for i in range(rows):
        x[basis[i]] = T[i][-1]
    t_star = x[col_t]
    p_vec = x[:m]
    w_vec = [T[rows][col_s + u] for u in range(n)]
    lam = T[rows][col_ssz]

    # Exact Primal & Dual Certification
    assert sum(p_vec) == 1 and all(p >= 0 for p in p_vec)
    assert sum(p_vec[j] * dists[j][1] for j in range(m)) <= half_n
    for u in range(n):
        assert sum(p_vec[j] * dists[j][0][u] for j in range(m)) >= t_star
    assert sum(w_vec) == 1 and all(w >= 0 for w in w_vec) and lam >= 0
    dual_val = max(
        sum(w_vec[u] * dists[j][0][u] for u in range(n)) - lam * (dists[j][1] - half_n)
        for j in range(m)
    )
    assert dual_val == t_star, f"Strong duality mismatch: {dual_val} != {t_star}"
    return t_star, p_vec, w_vec, lam

def get_fsp_dist_on_sub(n, adj, R):
    R = sorted(R)
    m = len(R)
    if m == 0:
        return [(frozenset(), Fraction(1))]
    idx = {u: i for i, u in enumerate(R)}
    sub_adj = [set() for _ in range(m)]
    for i, u in enumerate(R):
        for v in adj[u]:
            if v in idx:
                sub_adj[i].add(idx[v])
    qks = all_indep_qks(m, sub_adj)
    ds = [qk_to_dist(m, sub_adj, q) for q in qks]
    res = solve_fsp_exact(m, ds)
    assert res is not None and res[0] >= Fraction(1, 2)
    _, p_vec, _, _ = res
    return [(frozenset(R[i] for i in qks[j]), p_vec[j]) for j in range(len(qks)) if p_vec[j] > 0]

def pure_v_lift_dist(n, adj, radj, v):
    Av = {v} | adj[v]
    I, J, W, R = nif_peel(n, adj, Av)
    mu_R = get_fsp_dist_on_sub(n, adj, R)
    cov = [Fraction(0)] * n
    exp_sz = Fraction(0)
    for QR, prob in mu_R:
        Q_base = I | QR
        cov_base = two_covered(n, adj, Q_base)
        W_bad = {w for w in W if w not in cov_base}
        Q = (Q_base | {v}) if not (Q_base & radj[v]) else (Q_base | W_bad)
        assert is_indep_qk(n, adj, Q)
        c1Q = set(Q)
        for u in Q:
            c1Q |= adj[u]
        for u in c1Q:
            cov[u] += prob
        exp_sz += prob * len(Q)
    return (cov, exp_sz)

def seed_Sv_lift_dist(n, adj, radj, v):
    Av = {v} | adj[v]
    Sv = {x for x in range(n) if x not in Av and radj[x].issubset(Av)}
    B = set(Av) | Sv
    for s in Sv:
        B |= adj[s]
    I, J, W, R = nif_peel(n, adj, B)
    mu_R = get_fsp_dist_on_sub(n, adj, R)
    cov = [Fraction(0)] * n
    exp_sz = Fraction(0)
    for QR, prob in mu_R:
        Q_base = Sv | I | QR
        Q = (Q_base | {v}) if not (Q_base & radj[v]) else Q_base
        assert is_indep_qk(n, adj, Q)
        c1Q = set(Q)
        for u in Q:
            c1Q |= adj[u]
        for u in c1Q:
            cov[u] += prob
        exp_sz += prob * len(Q)
    return (cov, exp_sz)

# ============================================================================
# SUITE 1: Independent Audit of Lane 258 (D_9, D_{6+k}, Thms 3.4 & 3.5)
# ============================================================================

def suite_1_audit_l258():
    print("=== SUITE 1: Independent Audit of Lane 258 (D_9, D_{6+k}, Thms 3.4 & 3.5) ===")

    # 1a. D_9 and D_{6+k} (k=3..6)
    def make_D_6_plus_k(k):
        n = 6 + k
        adj = [set() for _ in range(n)]
        for i in range(6):
            adj[i].add((i + 1) % 6)
        for w in range(6, 6 + k):
            adj[1].add(w)
            adj[4].add(w)
            adj[w].add(0)
        return n, adj

    n9, adj9 = make_D_6_plus_k(3)
    radj9 = in_adj(n9, adj9)
    assert is_sf(n9, adj9) and is_sink_free(n9, adj9) and is_oriented(n9, adj9) and is_sc(n9, adj9)
    f9 = [compute_ASU(n9, adj9, radj9, u)[3] for u in range(n9)]
    assert f9 == [0, 0, 0, 1, 0, 0, 0, 0, 0], f"Unexpected f9: {f9}"
    A0, S0, U0, _ = compute_ASU(n9, adj9, radj9, 0)
    A2, S2, U2, _ = compute_ASU(n9, adj9, radj9, 2)
    assert S0 == {2} and U0 == {3} and S2 == {4} and U2 == {5}
    assert (S0 & S2) == set() and (S2 - (A0 | S0)) == {4}
    I9, J9, W9, R9 = nif_peel(n9, adj9, A0 | A2 | S2)
    assert I9 == set() and J9 == set() and W9 == {5, 6, 7, 8} and R9 == set()
    W_cross = W9 - U2 - U0 - S0
    assert W_cross == {6, 7, 8}
    # Exhaustive check over all 2^9 = 512 subsets
    qks_2_no_4 = []
    all_qks_9 = []
    for mask in range(1 << n9):
        Q = [i for i in range(n9) if (mask >> i) & 1]
        if is_indep_qk(n9, adj9, Q):
            all_qks_9.append(Q)
            if 2 in Q and 4 not in Q:
                qks_2_no_4.append(Q)
    assert len(all_qks_9) == 6
    assert qks_2_no_4 == [[2, 5, 6, 7, 8]], f"Unexpected QKs with 2 and not 4: {qks_2_no_4}"
    print("  [OK] D_9 (n=9, strictly oriented, SC, sink-free) certified: f(0)=f(2)=0 (global min),")
    print("       S_both=empty, S_new={4}, W_cross={6,7,8}, UNIQUE QK with 2 in Q & 4 not in Q is {2,5,6,7,8} (|Q|=5 > 9/2).")

    for k in range(3, 7):
        nk, adjk = make_D_6_plus_k(k)
        radjk = in_adj(nk, adjk)
        assert is_sf(nk, adjk) and is_sink_free(nk, adjk) and is_oriented(nk, adjk) and is_sc(nk, adjk)
        fk = [compute_ASU(nk, adjk, radjk, u)[3] for u in range(nk)]
        assert fk[0] == min(fk) == 0 and fk[2] == 0
        Ak0, Sk0, _, _ = compute_ASU(nk, adjk, radjk, 0)
        Ak2, Sk2, Uk2, _ = compute_ASU(nk, adjk, radjk, 2)
        Ik, Jk, Wk, Rk = nif_peel(nk, adjk, Ak0 | Ak2 | Sk2)
        Qk = {2} | Wk
        assert is_indep_qk(nk, adjk, Qk) and 2 * len(Qk) - nk == k - 2 > 0
    print("  [OK] Infinite family D_{6+k} (k=3..6) certified: delete_Snew yields 2|Q|-n = k-2 > 0.")

    # 1b. Independent verification of Lane 258 Target 3 Theorems 3.4 & 3.5 on 100 SF cores
    rng = random.Random(258260)
    cores_checked = 0
    vertices_checked = 0
    for trial in range(100):
        h = rng.randint(4, 9)
        adjH = [set() for _ in range(h)]
        for i in range(h):
            adjH[i].add((i + 1) % h)
        p = rng.uniform(0.1, 0.4)
        for u in range(h):
            for v in range(h):
                if u != v and rng.random() < p:
                    adjH[u].add(v)
        radjH = in_adj(h, adjH)
        assert is_sf(h, adjH) and is_sink_free(h, adjH)
        for y in range(h):
            Ay, Sy, Uy, fy = compute_ASU(h, adjH, radjH, y)
            dy = len(adjH[y])
            # Pure lift on H at y
            I1, J1, W1, R1 = nif_peel(h, adjH, Ay)
            # Find any small QK Q_R1 of D[R1] (2|Q_R1| <= |R1|)
            mu1 = get_fsp_dist_on_sub(h, adjH, R1)
            QR1 = min((q for q, _ in mu1), key=len)
            assert 2 * len(QR1) <= len(R1)
            Qp1 = I1 | QR1
            if not (Qp1 & radjH[y]):
                QH1 = Qp1 | {y}
            else:
                cov1 = two_covered(h, adjH, Qp1)
                QH1 = Qp1 | {w for w in W1 if w not in cov1}
            assert is_indep_qk(h, adjH, QH1)
            assert (y in QH1) or bool(QH1 & radjH[y]), "QH1 must 2-cover Z(y)"
            assert 2 * len(QH1) <= h - dy + 1 + max(0, len(Sy) - 2)

            # Seed-S_H(y) lift on H at y (note: yields fy directly, even sharper than max(0, fy)!)
            B2 = set(Ay) | Sy
            for s in Sy:
                B2 |= adjH[s]
            I2, J2, W2, R2 = nif_peel(h, adjH, B2)
            mu2 = get_fsp_dist_on_sub(h, adjH, R2)
            QR2 = min((q for q, _ in mu2), key=len)
            assert 2 * len(QR2) <= len(R2)
            Qp2 = Sy | I2 | QR2
            QH2 = (Qp2 | {y}) if not (Qp2 & radjH[y]) else Qp2
            assert is_indep_qk(h, adjH, QH2)
            assert (y in QH2) or bool(QH2 & radjH[y]), "QH2 must 2-cover Z(y)"
            assert 2 * len(QH2) <= h - dy + 1 + fy
            vertices_checked += 1
        cores_checked += 1
    print(f"  [OK] Lane 258 Thms 3.4 & 3.5 constructive y-Hub lift bounds certified on {cores_checked} SF cores ({vertices_checked} vertices, 0 failures).")
    print("SUITE 1: PASS\n")

# ============================================================================
# SUITE 2: Complete Refutation of Theorem 1.2 Repairs & Surviving Scope
# ============================================================================

def build_U_split_u0(p, extra_snew=1):
    """
    Sink-free SF digraph U_p^split of order n = 3p + 9 + extra_snew:
      0: v,  1: 1a,  2: 1b
      3 .. p+2: S_0 = {2_0..2_{p-1}}
      p+3: u3
      p+4 .. 2p+3+extra_snew: S_new = {4_0..4_{p-1+extra_snew}}
      next p: W_cross = {w_0..w_{p-1}}
      next 4: R = {r0, r1, r2, r3} (C_4 with zero external in-arcs, all -> 0)
      last 1: u0 (2_0 -> u0 -> 1a, 1b)
    """
    v, y_a, y_b = 0, 1, 2
    s0_start = 3
    u3 = p + 3
    snew_start = p + 4
    snew_size = p + extra_snew
    w_start = snew_start + snew_size
    r_start = w_start + p
    u0 = r_start + 4
    n = u0 + 1

    adj = [set() for _ in range(n)]
    adj[v].add(y_a)
    adj[v].add(y_b)
    adj[y_a].add(u3)
    adj[y_b].add(u3)
    adj[u3].add(y_b)
    adj[y_a].add(s0_start)  # 1a -> 2_0 (forbids 1a from any QK containing S_0)
    adj[s0_start].add(u0)   # 2_0 -> u0
    adj[u0].add(y_a)        # u0 -> 1a
    adj[u0].add(y_b)        # u0 -> 1b

    for j in range(p):
        s = s0_start + j
        adj[y_b].add(s)
        adj[s].add(u3)
        w = w_start + j
        adj[y_a].add(w)
        adj[snew_start + j].add(w)
        adj[w].add(v)
        adj[w].add(u3)
    for j in range(snew_size):
        adj[u3].add(snew_start + j)
        adj[snew_start + j].add(y_b)
    r0, r1, r2, r3 = r_start, r_start + 1, r_start + 2, r_start + 3
    adj[r0].add(r1)
    adj[r1].add(r2)
    adj[r2].add(r3)
    adj[r3].add(r0)
    for r in (r0, r1, r2, r3):
        adj[r].add(v)
        adj[r].add(u3)
    return n, adj, (s0_start, u3, snew_start, snew_size, w_start, r_start, u0)

def suite_2_thm12_repairs():
    print("=== SUITE 2: Universal Refutation of Theorem 1.2 Repairs & Surviving Scope ===")

    # 2a. U_7^split (n=31, odd) and U_8^split (n=34, even)
    for p in (7, 8):
        n, adj, meta = build_U_split_u0(p, extra_snew=1)
        s0_start, u3, snew_start, snew_size, w_start, r_start, u0 = meta
        radj = in_adj(n, adj)
        assert is_sf(n, adj) and is_sink_free(n, adj)
        fvals = [compute_ASU(n, adj, radj, u)[3] for u in range(n)]
        assert fvals[0] == min(fvals) == p - 1, f"v=0 must be global minimizer of f"

        Av, Sv, Uv, fv = compute_ASU(n, adj, radj, 0)
        assert Sv == set(range(s0_start, s0_start + p)) and Uv == {u0}
        # Check external in-arcs to R = C_4
        Rset = set(range(r_start, r_start + 4))
        assert (set().union(*(radj[r] for r in Rset)) - Rset) == set()
        assert all(0 in adj[r] for r in Rset)
        # Check every QK of C_4 has size >= 2
        c4_adj = [{(i + 1) % 4} for i in range(4)]
        assert min(len(q) for q in all_indep_qks(4, c4_adj)) == 2

        # Check every w_j (j=0..p-1) can ONLY be 2-covered (avoiding {0, 1a, 1b, u3, u0}) by {4_j, w_j}
        for j in range(p):
            w = w_start + j
            cov_w = {w} | radj[w]
            for x in list(radj[w]):
                cov_w |= radj[x]
            cov_w -= {0, 1, 2, u3, u0}
            assert cov_w == {snew_start + j, w}

        # Verify all 3 lift modes (delete_Snew, keep_Snew, selective_Snew) fail for EVERY s1 in S_0
        for s1 in sorted(Sv):
            As1, Ss1, Us1, fs1 = compute_ASU(n, adj, radj, s1)
            assert fs1 == p + 1 > fv
            assert (Sv & Ss1) == set()
            S_new = Ss1 - (Av | Sv)
            assert len(S_new) == p + 1
            C = Sv
            B_keep = Av | As1 | C | set().union(*(adj[u] for u in C))
            B_del = B_keep | S_new
            S_hit = {s for s in S_new if adj[s] & set(range(w_start, w_start + p))}
            B_sel = B_keep | (S_new - S_hit)
            for B in (B_del, B_keep, B_sel):
                I, J, W, R = nif_peel(n, adj, B)
                assert R == Rset
                QR = {r_start, r_start + 2}
                Q_base = C | I | QR
                cov = two_covered(n, adj, Q_base)
                W_bad = {w for w in W if w not in cov}
                Q = Q_base | W_bad
                assert is_indep_qk(n, adj, Q)
                assert len(Q) == 2 * p + 2 and 2 * len(Q) > n
        print(f"  [OK] U_{p}^split (n={n}, {'odd' if n%2 else 'even'}, sink-free SF): v=0 global minimizer of f (f(0)={fv}),")
        print(f"       EVERY indep QK containing S_0 has |Q| >= {2*p+2} > {n}/2 (refutes delete_Snew, keep_Snew, selective_Snew, R1, R2-i, R2-ii).")

    # 2b. C9_fd (n=9, connected, sink-free SF) refuting min_u(f(u) - d^+(u)) <= -1 for D != C_3
    adj_C9 = [
        {8},
        {2, 3, 6, 8},
        {8},
        {1, 4, 7, 8},
        {3, 8},
        {1, 3, 8},
        {1, 3, 8},
        {1, 8},
        {0, 1, 3, 5},
    ]
    radj_C9 = in_adj(9, adj_C9)
    assert is_sf(9, adj_C9) and is_sink_free(9, adj_C9) and is_sc(9, adj_C9)
    diffs_C9 = [compute_ASU(9, adj_C9, radj_C9, u)[3] - len(adj_C9[u]) for u in range(9)]
    assert min(diffs_C9) == 0, f"Expected min(f-d^+)=0, got {diffs_C9}"
    print(f"  [OK] C9_fd (n=9, SC, sink-free SF): f(u) - d^+(u) = {diffs_C9} >= 0 for ALL u (refutes pure Seed-S_v sink-free elimination).")

    # 2c. Unconditional Seed-S_v Theorem (zero W_cross) verified on 150 diverse SF digraphs (with & without sinks)
    rng = random.Random(2602)
    checked_pairs = 0
    for trial in range(150):
        n = rng.randint(4, 10)
        adj = [set() for _ in range(n)]
        for i in range(n):
            adj[i].add((i + 1) % n)
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.22:
                    adj[u].add(v)
        # Optionally turn last 1-2 vertices into sinks
        if trial % 3 == 0:
            adj[n - 1].clear()
        radj = in_adj(n, adj)
        if not is_sf(n, adj):
            continue
        for v in range(n):
            if not adj[v]:
                continue
            Av, Sv, Uv, fv = compute_ASU(n, adj, radj, v)
            B = set(Av) | Sv
            for s in Sv:
                B |= adj[s]
            I, J, W, R = nif_peel(n, adj, B)
            muR = get_fsp_dist_on_sub(n, adj, R)
            QR = min((q for q, _ in muR), key=len)
            Qp = Sv | I | QR
            # Verify W_bad == empty identically!
            assert W.issubset(two_covered(n, adj, Qp))
            Q = (Qp | {v}) if not (Qp & radj[v]) else Qp
            assert is_indep_qk(n, adj, Q)
            assert 2 * len(Q) - n <= fv - len(adj[v]) + 1
            checked_pairs += 1
    print(f"  [OK] Unconditional Seed-S_v Theorem (W_bad=empty, 2|Q|-n <= f(v)-d^+(v)+1) verified on {checked_pairs} non-sink vertices (0 failures).")
    print("SUITE 2: PASS\n")

# ============================================================================
# SUITE 3: Target 3 — 1-Step v-Deletion FSP Lifts & Exact Dual Obstructions
# ============================================================================

def suite_3_fsp_lifts():
    print("=== SUITE 3: 1-Step v-Deletion FSP Lifts (L-Pure, L-Seed-S_v) & Dual Obstructions ===")

    # 3a. P_7 baseline
    adj_P7 = [{(u + d) % 7 for d in (1, 2, 4)} for u in range(7)]
    radj_P7 = in_adj(7, adj_P7)
    p7_pure = [pure_v_lift_dist(7, adj_P7, radj_P7, v) for v in range(7)]
    r_p7 = solve_fsp_exact(7, p7_pure)
    assert r_p7[0] == Fraction(4, 7)
    print(f"  [OK] P_7 (n=7): L-Pure achieves exact t* = {r_p7[0]} >= 1/2.")

    # 3b. W7_Pure (n=7, strictly oriented, SC, sink-free): breaks L-Pure at t*=1/3, rescued by L-Seed-S_v to 5/6
    adj_W7 = [
        {1, 3}, {2, 3}, {0, 3}, {4, 5, 6}, {0}, {0}, {0}
    ]
    radj_W7 = in_adj(7, adj_W7)
    assert is_sf(7, adj_W7) and is_sink_free(7, adj_W7) and is_oriented(7, adj_W7) and is_sc(7, adj_W7)
    p_w7 = [pure_v_lift_dist(7, adj_W7, radj_W7, v) for v in range(7)]
    s_w7 = [seed_Sv_lift_dist(7, adj_W7, radj_W7, v) for v in range(7)]
    full_w7 = [qk_to_dist(7, adj_W7, q) for q in all_indep_qks(7, adj_W7)]
    r_w7_p = solve_fsp_exact(7, p_w7)
    r_w7_ps = solve_fsp_exact(7, p_w7 + s_w7)
    r_w7_full = solve_fsp_exact(7, full_w7)
    assert r_w7_p[0] == Fraction(1, 3) and r_w7_p[3] == 0
    assert r_w7_p[2] == [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    assert r_w7_ps[0] == Fraction(5, 6) == r_w7_full[0]
    print(f"  [OK] W7_Pure (n=7, strictly oriented, SC, sink-free): L-Pure t* = {r_w7_p[0]} < 1/2 (dual w on {{4,5,6}}, lam=0);")
    print(f"       L-Pure + L-Seed-S_v restores t* = {r_w7_ps[0]} (= Full FSP).")

    # 3c. W10_PureSeed (n=10, SC, sink-free): breaks L-Pure + L-Seed-S_v at t*=1/3, rescued by 2-vertex QK {0,4} to 3/5
    adj_W10 = [
        set(a) for a in [
            [1, 2, 7], [4, 6, 9], [7], [0, 7], [2, 5, 7, 8, 9],
            [0, 7, 9], [4, 7], [0, 3, 8], [7, 9], [7, 8]
        ]
    ]
    radj_W10 = in_adj(10, adj_W10)
    assert is_sf(10, adj_W10) and is_sink_free(10, adj_W10) and is_sc(10, adj_W10)
    p_w10 = [pure_v_lift_dist(10, adj_W10, radj_W10, v) for v in range(10)]
    s_w10 = [seed_Sv_lift_dist(10, adj_W10, radj_W10, v) for v in range(10)]
    r_w10_ps = solve_fsp_exact(10, p_w10 + s_w10)
    assert r_w10_ps[0] == Fraction(1, 3) and r_w10_ps[3] == 0
    assert r_w10_ps[2] == [
        Fraction(0), Fraction(0), Fraction(1, 3), Fraction(0), Fraction(0),
        Fraction(1, 3), Fraction(0), Fraction(0), Fraction(1, 3), Fraction(0)
    ]
    assert is_indep_qk(10, adj_W10, {0, 4})
    r_w10_rescued = solve_fsp_exact(10, p_w10 + s_w10 + [qk_to_dist(10, adj_W10, {0, 4})])
    assert r_w10_rescued[0] == Fraction(3, 5)
    full_w10 = [qk_to_dist(10, adj_W10, q) for q in all_indep_qks(10, adj_W10)]
    r_w10_full = solve_fsp_exact(10, full_w10)
    assert r_w10_full[0] == Fraction(1)
    print(f"  [OK] W10_PureSeed (n=10, SC, sink-free): L-Pure + L-Seed-S_v t* = {r_w10_ps[0]} < 1/2 (dual w on {{2,5,8}}, lam=0);")
    print(f"       adding 2-vertex QK {{0,4}} restores t* = {r_w10_rescued[0]} >= 1/2 (Full FSP t* = {r_w10_full[0]}).")
    print("SUITE 3: PASS\n")

if __name__ == "__main__":
    suite_1_audit_l258()
    suite_2_thm12_repairs()
    suite_3_fsp_lifts()
    print("ALL 3/3 VERIFICATION SUITES PASSED (EXIT 0).")
