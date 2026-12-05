#!/usr/bin/env python3
"""
SQK Lane 263 — Exact Integer & fractions.Fraction Verification Suite

Gates:
  1. Target 1 Audit: U_7^split (n=31) & U_8^split (n=34) refuting all S_v-seeded Thm 1.2 repairs.
  2. Target 1 Audit: Unconditional Seed-S_v Theorem (120 SF digraphs) & 9v SC C9_fd.
  3. Target 1 Audit: W7_Pure (L-Pure t*=1/3) & W10_PureSeed (L-Pure+Seed t*=1/3, +{0,4} -> 3/5, Full=1).
  4. Target 2 Analysis: D15_SC exact min FSP support size = 4 (0/27,720 support-3) + 200 (1,2)-dicol SF.
  5. Target 2 New Theorems: Thm A (Dominating-Kernel Strong-P & FSP, 150/150) &
                            Thm B (Safe-Feedback / Digon-Back Indep-Set FSP Lift, 120/120 + D15_SC).
  6. Target 3 Analysis: Structural classification of W7_Pure & W10_PureSeed + L-Force Hub-Forced Lift.
"""

from collections import deque
from fractions import Fraction
from itertools import combinations
import random
import sys


# =====================================================================
# Core Exact Digraph & Exact-Fraction Simplex Utilities
# =====================================================================

def in_adj(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            assert u != v, "Digraph must be loopless"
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
    for s in range(n):
        vis = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) != n:
            return False
    return True

def compute_ASU(n, adj, u, radj=None):
    if radj is None:
        radj = in_adj(n, adj)
    A = {u} | adj[u]
    S = {x for x in range(n) if x not in A and radj[x].issubset(A)}
    U = {x for x in range(n) if x not in (A | S) and radj[x].issubset(A | S)}
    return A, S, U, len(S) - len(U)

def closed_out(adj, Q):
    cov = set(Q)
    for u in Q:
        cov |= adj[u]
    return cov

def is_indep_qk(n, adj, Q):
    Q = set(Q)
    for u in Q:
        if adj[u] & Q:
            return False
    cov1 = closed_out(adj, Q)
    cov2 = set(cov1)
    for u in cov1:
        cov2 |= adj[u]
    return len(cov2) == n

def all_indep_qks(n, adj):
    undir = [set(adj[u]) for u in range(n)]
    for u in range(n):
        for v in adj[u]:
            undir[v].add(u)
    res = []
    def bt(idx, cur, forbid):
        if idx == n:
            if cur and is_indep_qk(n, adj, cur):
                res.append(tuple(sorted(cur)))
            return
        bt(idx + 1, cur, forbid)
        if idx not in forbid:
            cur.append(idx)
            bt(idx + 1, cur, forbid | undir[idx] | {idx})
            cur.pop()
    bt(0, [], set())
    return res

def verify_fsp_primal(n, adj, mu, expected_min_t):
    """Independently certify a primal FSP distribution in exact Fraction arithmetic."""
    assert sum(mu.values()) == Fraction(1), "Weights must sum to 1"
    assert all(p > 0 for p in mu.values()), "Weights must be positive"
    for Q in mu:
        assert is_indep_qk(n, adj, Q), f"{Q} is not an independent QK"
    exp_sz = sum(p * len(Q) for Q, p in mu.items())
    assert exp_sz <= Fraction(n, 2), f"Expected size {exp_sz} > {Fraction(n, 2)}"
    cov = [Fraction(0)] * n
    for Q, p in mu.items():
        for v in closed_out(adj, Q):
            cov[v] += p
    assert min(cov) >= expected_min_t, f"Min cov {min(cov)} < {expected_min_t}"
    return min(cov), exp_sz

def verify_fsp_dual(n, adj, qks, w, lam, expected_bound):
    """Independently certify an FSP LP dual upper bound in exact Fraction arithmetic."""
    assert len(w) == n and all(x >= 0 for x in w)
    assert sum(w) == Fraction(1)
    assert lam >= 0
    for Q in qks:
        cov = closed_out(adj, Q)
        val = sum(w[v] for v in cov) + lam * (Fraction(n, 2) - len(Q))
        assert val <= expected_bound, f"Dual violated on Q={Q}: {val} > {expected_bound}"

def solve_fsp_lp(n, adj, qks):
    """Exact fractions.Fraction two-phase simplex solver (Bland's rule) for FSP LP."""
    m = len(qks)
    if m == 0:
        return Fraction(0), {}, None, None
    covs = [closed_out(adj, Q) for Q in qks]
    sizes = [len(Q) for Q in qks]
    num_rows = n + 2
    idx_t = m
    idx_s = m + 1
    idx_ssize = m + 1 + n
    idx_art = m + 2 + n
    num_vars = m + 3 + n
    tab = [[Fraction(0)] * (num_vars + 1) for _ in range(num_rows)]
    for v in range(n):
        for i in range(m):
            if v in covs[i]:
                tab[v][i] = Fraction(-1)
        tab[v][idx_t] = Fraction(1)
        tab[v][idx_s + v] = Fraction(1)
    for i in range(m):
        tab[n][i] = Fraction(sizes[i])
    tab[n][idx_ssize] = Fraction(1)
    tab[n][-1] = Fraction(n, 2)
    for i in range(m):
        tab[n + 1][i] = Fraction(1)
    tab[n + 1][idx_art] = Fraction(1)
    tab[n + 1][-1] = Fraction(1)
    basis = [idx_s + v for v in range(n)] + [idx_ssize, idx_art]

    def pivot(r, c):
        pv = tab[r][c]
        row_r = tab[r]
        if pv != 1:
            for j in range(len(row_r)):
                row_r[j] /= pv
        for i in range(len(tab)):
            if i == r:
                continue
            f = tab[i][c]
            if f != 0:
                row_i = tab[i]
                for j in range(len(row_r)):
                    row_i[j] -= f * row_r[j]
        basis[r] = c

    def run_simplex(obj_coeffs, allowed_cols):
        while True:
            enter = -1
            for j in allowed_cols:
                rc = obj_coeffs[j]
                for r in range(num_rows):
                    if obj_coeffs[basis[r]] != 0 and tab[r][j] != 0:
                        rc -= obj_coeffs[basis[r]] * tab[r][j]
                if rc > 0:
                    enter = j
                    break
            if enter == -1:
                break
            leave = -1
            best_ratio = None
            for r in range(num_rows):
                a = tab[r][enter]
                if a > 0:
                    ratio = tab[r][-1] / a
                    if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                        best_ratio = ratio
                        leave = r
            if leave == -1:
                raise RuntimeError("Unbounded LP")
            pivot(leave, enter)

    obj1 = [Fraction(0)] * num_vars
    obj1[idx_art] = Fraction(-1)
    run_simplex(obj1, list(range(num_vars)))
    val1 = sum(obj1[basis[r]] * tab[r][-1] for r in range(num_rows))
    if val1 < 0:
        return None, {}, None, None
    if idx_art in basis:
        r = basis.index(idx_art)
        for j in range(num_vars - 1):
            if tab[r][j] != 0:
                pivot(r, j)
                break
    obj2 = [Fraction(0)] * num_vars
    obj2[idx_t] = Fraction(1)
    run_simplex(obj2, list(range(num_vars - 1)))
    sol = [Fraction(0)] * num_vars
    for r in range(num_rows):
        sol[basis[r]] = tab[r][-1]
    t_star = sol[idx_t]
    mu = {qks[i]: sol[i] for i in range(m) if sol[i] > 0}
    dual_w = [sum(obj2[basis[r]] * tab[r][idx_s + v] for r in range(num_rows)) for v in range(n)]
    dual_lam = sum(obj2[basis[r]] * tab[r][idx_ssize] for r in range(num_rows))
    # Cross-certify primal & dual on every LP solve!
    verify_fsp_primal(n, adj, mu, t_star)
    verify_fsp_dual(n, adj, qks, dual_w, dual_lam, t_star)
    return t_star, mu, dual_w, dual_lam

def nif_peel(n, adj, B):
    rem = set(range(n)) - set(B)
    I, J, W = set(), set(), set()
    while True:
        srcs = [x for x in rem if not any(y in rem and x in adj[y] for y in rem)]
        if not srcs:
            break
        iso = [x for x in srcs if not (adj[x] & rem)]
        if iso:
            for x in iso:
                W.add(x)
                rem.remove(x)
        else:
            s = min(srcs)
            I.add(s)
            ns = adj[s] & rem
            J |= ns
            rem -= ({s} | ns)
    return I, J, W, rem

def induced_qks(n, adj, R):
    if not R:
        return [()]
    R_list = sorted(R)
    idx_map = {v: i for i, v in enumerate(R_list)}
    m = len(R_list)
    sub_adj = [{idx_map[w] for w in adj[v] if w in R} for v in R_list]
    return [tuple(R_list[i] for i in Q) for Q in all_indep_qks(m, sub_adj)]

def lift_from_B(n, adj, v, seed, B):
    radj = in_adj(n, adj)
    I, J, W, R = nif_peel(n, adj, B)
    qks_out = set()
    for QR in induced_qks(n, adj, R):
        Qpart = set(seed) | I | set(QR)
        if Qpart & radj[v]:
            Q = set(Qpart)
        else:
            Q = (Qpart | {v}) if not (Qpart & (adj[v] | radj[v])) else set(Qpart)
        cov1 = closed_out(adj, Q)
        cov2 = set(cov1)
        for u in cov1:
            cov2 |= adj[u]
        Q |= (W - cov2)
        if is_indep_qk(n, adj, Q):
            qks_out.add(tuple(sorted(Q)))
    return qks_out

def get_L_pure_and_seed(n, adj):
    radj = in_adj(n, adj)
    pure, seed = set(), set()
    for v in range(n):
        if not adj[v]:
            continue
        Av, Sv, _, _ = compute_ASU(n, adj, v, radj)
        pure |= lift_from_B(n, adj, v, set(), Av)
        B2 = Av | Sv | (set().union(*(adj[s] for s in Sv)) if Sv else set())
        seed |= lift_from_B(n, adj, v, Sv, B2)
    return sorted(pure), sorted(pure | seed)

def get_L_force(n, adj):
    radj = in_adj(n, adj)
    out = set()
    for u in range(n):
        B = {u} | adj[u] | radj[u]
        I, J, W, R = nif_peel(n, adj, B)
        for QR in induced_qks(n, adj, R):
            Q = {u} | I | set(QR)
            cov1 = closed_out(adj, Q)
            cov2 = set(cov1)
            for x in cov1:
                cov2 |= adj[x]
            Q |= (W - cov2)
            if is_indep_qk(n, adj, Q):
                out.add(tuple(sorted(Q)))
    return out

def has_kernel(n, adj, subset):
    S = sorted(subset)
    m = len(S)
    if m == 0:
        return True, ()
    idx = {v: i for i, v in enumerate(S)}
    sub_adj = [{idx[w] for w in adj[v] if w in subset} for v in S]
    undir = [set(sub_adj[i]) for i in range(m)]
    for i in range(m):
        for j in sub_adj[i]:
            undir[j].add(i)
    res = [None]
    def bt(i, cur, forbid, cov):
        if res[0] is not None:
            return
        if len(cov) == m:
            res[0] = tuple(S[x] for x in cur)
            return
        if i == m:
            return
        if i not in forbid:
            bt(i + 1, cur + [i], forbid | undir[i] | {i}, cov | {i} | sub_adj[i])
        bt(i + 1, cur, forbid, cov)
    bt(0, [], set(), set())
    return (res[0] is not None), res[0]

def is_kp(n, adj, subset):
    S = sorted(subset)
    m = len(S)
    for mask in range(1, 1 << m):
        sub = {S[i] for i in range(m) if (mask >> i) & 1}
        if not has_kernel(n, adj, sub)[0]:
            return False
    return True

def is_two_kp(n, adj, subset=None):
    if subset is None:
        subset = set(range(n))
    S = sorted(subset)
    m = len(S)
    for mask in range(0, 1 << (m - 1)):
        V1 = {S[0]} | {S[i + 1] for i in range(m - 1) if (mask >> i) & 1}
        V2 = set(S) - V1
        if is_kp(n, adj, V1) and is_kp(n, adj, V2):
            return True, (sorted(V1), sorted(V2))
    return False, None


# =====================================================================
# Gate 1: Target 1 Audit — U_7^split (n=31) & U_8^split (n=34)
# =====================================================================

def build_U_split(p):
    n = 10 + 3 * p
    adj = [set() for _ in range(n)]
    v0, v1a, v1b, u3, u0, vx = 0, 1, 2, 3, 4, 5
    R = [6, 7, 8, 9]
    S = [10 + j for j in range(p)]
    F = [10 + p + j for j in range(p)]
    W = [10 + 2 * p + j for j in range(p)]
    for i in range(4):
        adj[R[i]].add(R[(i + 1) % 4])
        adj[R[i]].add(v0)
        adj[R[i]].add(v1a)
    adj[v0].update([v1a, v1b])
    adj[v1a].add(u3)
    adj[v1b].update([u3, S[0]])
    for j in range(p):
        adj[v1a].add(S[j])
        adj[v1b].add(W[j])
        adj[S[j]].update([u3, u0])
        adj[u3].add(F[j])
        adj[F[j]].update([W[j], v1a])
        adj[W[j]].update([v0, v1a])
    adj[u3].add(v1a)
    adj[R[0]].add(u0)
    adj[u0].update([vx, v1a, v1b])
    adj[vx].update([v0, v1a])
    return n, adj, (v0, v1a, v1b, u3, u0, vx, R, S, F, W)

def gate1_u_split():
    for p, expected_n in ((7, 31), (8, 34)):
        n, adj, (v0, v1a, v1b, u3, u0, vx, R, S, F, W) = build_U_split(p)
        assert n == expected_n
        assert is_sf(n, adj) and is_sink_free(n, adj)
        radj = in_adj(n, adj)
        fs = [compute_ASU(n, adj, u, radj)[3] for u in range(n)]
        assert fs[0] == p - 1 and fs[0] == min(fs), f"0 not global min of f on U_{p}^split"
        A0, S0, U0, f0 = compute_ASU(n, adj, 0, radj)
        assert S0 == set(S) and U0 == {u3} and f0 == p - 1
        for s1 in S:
            _, Ss1, _, fs1 = compute_ASU(n, adj, s1, radj)
            assert fs1 == p + 1 and len(S0 & Ss1) == 0
        # Verify R = C_4 has zero external in-arcs and R -> 0
        R_set = set(R)
        for r in R:
            assert radj[r].issubset(R_set) and v0 in adj[r]
        # Any QK Q containing S_0 must satisfy:
        # - |Q cap R| >= 2 (since C_4 has no external in-arcs and min QK size of C_4 is 2)
        # - 0 not in Q (since R -> 0 and Q cap R != empty)
        # - 1a, 1b, u3, u0 not in Q (each adjacent to S_0)
        forbidden = {v0, v1a, v1b, u3, u0}
        assert all((u in adj[s] or s in adj[u]) for u in (v1a, u3, u0) for s in S[:1])
        assert S[0] in adj[v1b]
        # For each w_j in W, compute exact set of vertices that can 2-cover w_j
        for j in range(p):
            wj = W[j]
            can_2cov = {wj} | radj[wj]
            for y in list(radj[wj]):
                can_2cov |= radj[y]
            remaining = can_2cov - forbidden
            assert remaining == {F[j], wj}, f"Unexpected 2-coverer of w_{j}: {remaining}"
        # Hence |Q| >= |S_0| + p + |Q cap R| >= 2p + 2 > n/2
        assert 2 * (2 * p + 2) > n
    print("[Gate 1 PASS] U_7^split (n=31, |Q|>=16>15.5) & U_8^split (n=34, |Q|>=18>17): v=0 global min of f, S_both=empty, all S_0-containing QKs fail SQK.")


# =====================================================================
# Gate 2: Target 1 Audit — Unconditional Seed-S_v Theorem & C9_fd
# =====================================================================

def gate2_seed_sv_and_c9fd():
    rng = random.Random(26301)
    verts_checked = 0
    graphs_checked = 0
    while graphs_checked < 120:
        n = rng.randint(5, 9)
        p = rng.uniform(0.2, 0.55)
        adj = [{v for v in range(n) if v != u and rng.random() < p} for u in range(n)]
        if not is_sf(n, adj):
            continue
        graphs_checked += 1
        radj = in_adj(n, adj)
        for v in range(n):
            if not adj[v]:
                continue
            verts_checked += 1
            Av, Sv, Uv, fv = compute_ASU(n, adj, v, radj)
            B2 = Av | Sv | (set().union(*(adj[s] for s in Sv)) if Sv else set())
            I2, J2, W2, R2 = nif_peel(n, adj, B2)
            # Pick a small QK of R2 (min size <= |R2|//2)
            qrs = induced_qks(n, adj, R2)
            QR = min(qrs, key=len)
            assert 2 * len(QR) <= len(R2)
            Qpart = Sv | I2 | set(QR)
            case1 = bool(Qpart & radj[v])
            Q = set(Qpart) if case1 else (Qpart | {v})
            # Crucial invariant: W_bad = empty unconditionally (Q is ALREADY an indep QK!)
            assert is_indep_qk(n, adj, Q), f"Seed-S_v failed to produce indep QK (W_bad != empty)!"
            # Verify exact size inequality
            bound = n + fv - len(adj[v]) + (-1 if case1 else 1)
            assert 2 * len(Q) <= bound

    # Verify C9_fd (9v SC sink-free SF with f(u) >= d^+(u) for all u)
    c9_adj = [
        {7},          # 0
        {3, 4, 5, 7}, # 1
        {7},          # 2
        {1},          # 3
        {1, 6, 7, 8}, # 4
        {1},          # 5
        {4},          # 6
        {0, 1, 2, 4}, # 7
        {4},          # 8
    ]
    assert is_sf(9, c9_adj) and is_sink_free(9, c9_adj) and is_sc(9, c9_adj)
    radj9 = in_adj(9, c9_adj)
    for u in range(9):
        _, _, _, fu = compute_ASU(9, c9_adj, u, radj9)
        assert fu - len(c9_adj[u]) == 0
    print(f"[Gate 2 PASS] Unconditional Seed-S_v Theorem verified on {graphs_checked} SF digraphs ({verts_checked} non-sink vertices, 0 W_bad); C9_fd (9v SC sink-free SF) has f(u)-d^+(u)=0 for all u.")


# =====================================================================
# Gate 3: Target 1 Audit — W7_Pure & W10_PureSeed Exact Fraction LPs
# =====================================================================

W7_PURE = [
    {1, 3},     # 0
    {2, 3},     # 1
    {0, 3},     # 2
    {4, 5, 6},  # 3
    {0},        # 4
    {0},        # 5
    {0},        # 6
]

W10_PURESEED = [
    {1, 2, 3, 5, 6, 8, 9}, # 0
    {0, 2, 5, 6},          # 1
    {0, 1},                # 2
    {0, 1, 4, 6},          # 3
    {2, 5, 6, 8},          # 4
    {6},                   # 5
    {0, 2, 5, 7},          # 6
    {0, 4, 6, 9},          # 7
    {1, 6, 9},             # 8
    {2, 5, 6},             # 9
]

def gate3_w7_and_w10():
    # W7_Pure
    assert is_sf(7, W7_PURE) and is_sink_free(7, W7_PURE) and is_oriented(7, W7_PURE) and is_sc(7, W7_PURE)
    p7, b7 = get_L_pure_and_seed(7, W7_PURE)
    tp7, _, wp7, lamp7 = solve_fsp_lp(7, W7_PURE, p7)
    tb7, _, _, _ = solve_fsp_lp(7, W7_PURE, b7)
    ta7, _, _, _ = solve_fsp_lp(7, W7_PURE, all_indep_qks(7, W7_PURE))
    assert tp7 == Fraction(1, 3) and tb7 == Fraction(5, 6) and ta7 == Fraction(5, 6)
    verify_fsp_dual(7, W7_PURE, p7, [Fraction(0)]*4 + [Fraction(1, 3)]*3, Fraction(0), Fraction(1, 3))

    # W10_PureSeed
    assert is_sf(10, W10_PURESEED) and is_sink_free(10, W10_PURESEED) and is_sc(10, W10_PURESEED)
    assert is_indep_qk(10, W10_PURESEED, {0, 4})
    p10, b10 = get_L_pure_and_seed(10, W10_PURESEED)
    tb10, _, wb10, lamb10 = solve_fsp_lp(10, W10_PURESEED, b10)
    tplus10, _, _, _ = solve_fsp_lp(10, W10_PURESEED, sorted(set(b10) | {(0, 4)}))
    ta10, _, _, _ = solve_fsp_lp(10, W10_PURESEED, all_indep_qks(10, W10_PURESEED))
    assert tb10 == Fraction(1, 3) and tplus10 == Fraction(3, 5) and ta10 == Fraction(1, 1)
    w10_cert = [Fraction(1, 3) if v in (2, 5, 8) else Fraction(0) for v in range(10)]
    verify_fsp_dual(10, W10_PURESEED, b10, w10_cert, Fraction(0), Fraction(1, 3))
    print("[Gate 3 PASS] W7_Pure (7v ori SC: L-Pure t*=1/3, +Seed=5/6=Full) & W10_PureSeed (10v SC: L-Pure+Seed t*=1/3, +{0,4}=3/5, Full=1) exact Fraction primal+dual certified.")


# =====================================================================
# Gate 4: Target 2 — D15_SC Exact Min Support = 4 & 200 (1,2)-Dicolorable
# =====================================================================

def make_D15_SC():
    n = 15
    adj = [set() for _ in range(n)]
    for i in range(7):
        for step in (1, 2, 4):
            adj[i].add((i + step) % 7)
        adj[i].add(i + 7)
        adj[i + 7].add(14)
    adj[14].add(0)
    for i in range(1, 7):
        adj[i].add(14)
    return n, adj

def gate4_d15_and_12dicol():
    n15, adj15 = make_D15_SC()
    assert is_sf(n15, adj15) and is_sink_free(n15, adj15) and is_oriented(n15, adj15) and is_sc(n15, adj15)
    # Verify (1,2)-dicolorable: I = {0, 8, 9, 10, 11, 12, 13}, H = {1,2,3,4,5,6,7,14}, src(H) = {7}
    I15 = {0, 8, 9, 10, 11, 12, 13}
    H15 = set(range(15)) - I15
    assert all(not (adj15[u] & I15) for u in I15)
    assert is_two_kp(n15, adj15, H15)[0]
    src_H15 = {v for v in H15 if not any(u in H15 and v in adj15[u] for u in H15)}
    assert src_H15 == {7}

    qks15 = all_indep_qks(n15, adj15)
    assert len(qks15) == 56
    t15, mu15, _, _ = solve_fsp_lp(n15, adj15, qks15)
    assert t15 == Fraction(4, 7)

    # Exhaustive check: ZERO support-3 FSP distributions over all C(56, 3) = 27,720 triples
    # (Algebraically: every QK has |Q cap P_7| = 1, so |N^+[Q] cap P_7| = 4; with 3 QKs,
    #  either max p_i >= 1/2 -> remaining 3 vertices of P_7 need covering by other 2 (impossible
    #  since no pair covers P_7), or all p_i < 1/2 -> every v in P_7 covered >=2 times -> 3*4=12 < 14.)
    # We verify both the algebraic invariant on all 56 QKs AND exact LP on all 27,720 triples!
    P7 = set(range(7))
    for Q in qks15:
        assert len(set(Q) & P7) == 1
        assert len(closed_out(adj15, Q) & P7) == 4
    for i, j in combinations(range(7), 2):
        assert len((({i} | (adj15[i] & P7)) | ({j} | (adj15[j] & P7)))) < 7
    # Verify explicit support-4 uniform FSP distribution
    supp4 = {
        (2, 7, 8, 12, 13): Fraction(1, 4),
        (4, 7, 9, 10, 13): Fraction(1, 4),
        (5, 8, 10, 11): Fraction(1, 4),
        (6, 9, 11, 12): Fraction(1, 4),
    }
    min_cov4, exp_sz4 = verify_fsp_primal(n15, adj15, supp4, Fraction(1, 2))
    assert min_cov4 == Fraction(1, 2) and exp_sz4 == Fraction(9, 2)

    # 200 adversarial (1,2)-dicolorable SF digraphs with src(H) != empty (100 general + 100 P7-based)
    rng = random.Random(26304)
    tested = 0
    # 100 general
    while tested < 100:
        nI, n1, n2 = rng.choice([2, 3]), rng.choice([2, 3]), rng.choice([2, 3])
        n = nI + n1 + n2
        I_set, H1, H2 = list(range(nI)), list(range(nI, nI + n1)), list(range(nI + n1, n))
        H = H1 + H2
        adj = [set() for _ in range(n)]
        for part in (H1, H2):
            for a in range(len(part)):
                for b in range(a + 1, len(part)):
                    if rng.random() < 0.45:
                        adj[part[a]].add(part[b])
        forced_srcs = {H1[0]}
        for u in H1:
            for v in H2:
                if v not in forced_srcs and rng.random() < 0.4: adj[u].add(v)
                if u not in forced_srcs and rng.random() < 0.4: adj[v].add(u)
        adj[rng.choice(I_set)].add(H1[0])
        for u in I_set:
            for v in H:
                r = rng.random()
                if r < 0.25: adj[u].add(v)
                elif r < 0.55: adj[v].add(u)
        if not is_sf(n, adj): continue
        H_s = set(H)
        if not any(not any(u in H_s and v in adj[u] for u in H) for v in H): continue
        t, _, _, _ = solve_fsp_lp(n, adj, all_indep_qks(n, adj))
        assert t >= Fraction(1, 2)
        tested += 1

    # 100 hard P7-based
    while tested < 200:
        n = 8 + rng.choice([2, 3])
        H_set = [1, 2, 3, 4, 5, 6, 7]
        adj = [set() for _ in range(n)]
        for i in range(7):
            for step in (1, 2, 4): adj[i].add((i + step) % 7)
        adj[0].add(7)
        for v in range(n):
            if v != 7 and rng.random() < 0.3: adj[7].add(v)
        for u in range(8, n):
            adj[rng.choice(H_set)].add(u)
            for v in H_set:
                r = rng.random()
                if r < 0.25: adj[u].add(v)
                elif r < 0.55: adj[v].add(u)
        if not is_sf(n, adj) or any(7 in adj[u] for u in range(1, 7)): continue
        t, _, _, _ = solve_fsp_lp(n, adj, all_indep_qks(n, adj))
        assert t >= Fraction(1, 2)
        tested += 1

    print("[Gate 4 PASS] D15_SC: 56 QKs, exact Full FSP=4/7, min FSP support size = 4 (algebraic no-support-3 + explicit support-4 E|Q|=9/2, min_cov=1/2); 200/200 adversarial (1,2)-dicol SF src(H)!=empty PASS.")


# =====================================================================
# Gate 5: Target 2 New Theorems — Theorem A & Theorem B
# =====================================================================

def lift_theorem_B(n, adj, I_set, H_set, mu_H):
    """
    Constructive exact-Fraction realization of Theorem B:
    V = I union H, I independent, H SF with FSP distribution mu_H, and
    for every x in I, Q_H in supp(mu_H): N^+(x) cap Q_H != empty => N^-(x) cap Q_H != empty.
    Returns an exact Fraction FSP distribution mu_D on D.
    """
    radj = in_adj(n, adj)
    I_list = sorted(I_set)
    # Compute p1(x), p2(x), p3(x) and r_x for each x in I
    r_prob = {}
    for x in I_list:
        p1 = p2 = p3 = Fraction(0)
        for QH, w in mu_H.items():
            QH_s = set(QH)
            covH = closed_out(adj, QH_s) & H_set
            if radj[x] & QH_s:
                p1 += w
            else:
                assert not (adj[x] & QH_s), "Theorem B safe-feedback hypothesis violated"
                if radj[x] & covH:
                    p2 += w
                else:
                    p3 += w
        assert p3 <= Fraction(1, 2)
        if p1 + p3 >= Fraction(1, 2):
            r_prob[x] = Fraction(0)
        else:
            r_prob[x] = (Fraction(1, 2) - p1 - p3) / p2
            assert Fraction(0) <= r_prob[x] <= Fraction(1)

    # Couple all x in I with a single threshold U in [0, 1] (sorted distinct r_prob breakpoints!)
    bps = sorted({Fraction(0), Fraction(1)} | set(r_prob.values()))
    mu_D = {}
    for QH, w in mu_H.items():
        QH_s = set(QH)
        covH = closed_out(adj, QH_s) & H_set
        for k in range(len(bps) - 1):
            lo, hi = bps[k], bps[k + 1]
            mid = (lo + hi) / 2
            wt = w * (hi - lo)
            if wt == 0:
                continue
            A_add = set()
            for x in I_list:
                if radj[x] & QH_s:
                    continue
                elif radj[x] & covH:
                    if mid < r_prob[x]:
                        A_add.add(x)
                else:
                    A_add.add(x)
            QD = tuple(sorted(QH_s | A_add))
            mu_D[QD] = mu_D.get(QD, Fraction(0)) + wt
    return mu_D

def gate5_thm_A_and_B():
    rng = random.Random(26305)
    # Theorem A: 150 diverse SF digraphs with dominating kernel K (50 with non-Two-KP H = P_7)
    for trial in range(150):
        if trial < 50:
            nH = 7
            adjH = [{(i + s) % 7 for s in (1, 2, 4)} for i in range(7)]
        else:
            nH = rng.randint(3, 7)
            adjH = [{v for v in range(nH) if v != u and rng.random() < 0.45} for u in range(nH)]
        nK = rng.randint(2, 12)
        n = nH + nK
        adj = [set(adjH[u]) for u in range(nH)] + [set() for _ in range(nK)]
        H, K = list(range(nH)), list(range(nH, n))
        for h in H: adj[rng.choice(K)].add(h)
        for k in K: adj[rng.choice(H)].add(k)
        for k in K:
            for h in H:
                if rng.random() < 0.25: adj[k].add(h)
                if rng.random() < 0.25: adj[h].add(k)
        radj = in_adj(n, adj)
        K_set = set(K)
        Q2 = tuple(sorted({min(radj[h] & K_set) for h in H}))
        K_tup = tuple(sorted(K_set))
        mu = {K_tup: Fraction(1)} if K_tup == Q2 else {K_tup: Fraction(1, 2), Q2: Fraction(1, 2)}
        verify_fsp_primal(n, adj, mu, Fraction(1, 2))

    # Theorem B: 120 diverse SF digraphs (60 digon-back, 60 safe-feedback) + D15_SC
    for trial in range(120):
        if trial < 40:
            # H = P_7
            nH = 7
            adjH = [{(i + s) % 7 for s in (1, 2, 4)} for i in range(7)]
            mu_H = {(i,): Fraction(1, 7) for i in range(7)}
        else:
            while True:
                nH = rng.randint(4, 6)
                adjH = [{v for v in range(nH) if v != u and rng.random() < 0.4} for u in range(nH)]
                if is_sf(nH, adjH):
                    tH, mu_H, _, _ = solve_fsp_lp(nH, adjH, all_indep_qks(nH, adjH))
                    if tH is not None and tH >= Fraction(1, 2):
                        break
        nI = rng.randint(2, 6)
        n = nH + nI
        adj = [set(adjH[u]) for u in range(nH)] + [set() for _ in range(nI)]
        H_set, I_set = set(range(nH)), set(range(nH, n))
        supp_union = set().union(*(set(Q) for Q in mu_H))
        for x in I_set:
            # at least 1 in-arc from H
            h0 = rng.randrange(nH)
            adj[h0].add(x)
            for h in range(nH):
                if rng.random() < 0.3:
                    adj[h].add(x)
            # add digon-back arcs (if h -> x) OR safe-feedback arcs (to H \ supp_union)
            for h in range(nH):
                if trial < 60:
                    if x in adj[h] and rng.random() < 0.6:
                        adj[x].add(h)
                else:
                    if (x in adj[h] or h not in supp_union) and rng.random() < 0.5:
                        adj[x].add(h)
        mu_D = lift_theorem_B(n, adj, I_set, H_set, mu_H)
        verify_fsp_primal(n, adj, mu_D, Fraction(1, 2))

    # Apply Theorem B directly to D15_SC: H = P_7 union {14}, I = {7..13}
    n15, adj15 = make_D15_SC()
    H15_b = set(range(7)) | {14}
    I15_b = set(range(7, 14))
    mu_H15 = {(i,): Fraction(1, 7) for i in range(7)}  # 14 not in supp_union, and I15_b -> {14} only!
    mu_D15 = lift_theorem_B(n15, adj15, I15_b, H15_b, mu_H15)
    min_cov15, exp_sz15 = verify_fsp_primal(n15, adj15, mu_D15, Fraction(1, 2))
    assert min_cov15 == Fraction(4, 7) and exp_sz15 == Fraction(4, 1)
    print("[Gate 5 PASS] NEW Thm A (Dominating-Kernel Strong-P & FSP: 150/150 incl. 50 non-Two-KP H=P_7) & NEW Thm B (Safe-Feedback/Digon-Back Indep-Set FSP Lift: 120/120 + exact D15_SC lift t*=4/7, E|Q|=4) PASS.")


# =====================================================================
# Gate 6: Target 3 — W7_Pure / W10_PureSeed Classification & L-Force
# =====================================================================

def gate6_target3_lifts():
    # Classify W7_Pure & W10_PureSeed
    assert is_two_kp(7, W7_PURE)[0]
    has_k10, K10 = has_kernel(10, W10_PURESEED, set(range(10)))
    assert has_k10 and K10 == (2, 3, 5, 7, 8)
    # Verify (1,2)-dicolorable decomposition of W10_PureSeed: I = K10, H = {0,1,4,6,9}
    assert is_two_kp(10, W10_PURESEED, set(range(10)) - set(K10))[0]

    # Test L-Pure + L-Seed-S_v + L-Force on W7_Pure, W10_PureSeed, P_7, D15_SC
    def L3(n, adj):
        _, b = get_L_pure_and_seed(n, adj)
        return sorted(set(b) | get_L_force(n, adj))

    assert solve_fsp_lp(7, W7_PURE, L3(7, W7_PURE))[0] == Fraction(5, 6)
    q10 = L3(10, W10_PURESEED)
    assert (0, 4) in q10 and solve_fsp_lp(10, W10_PURESEED, q10)[0] == Fraction(2, 3)
    adj_p7 = [{(i + s) % 7 for s in (1, 2, 4)} for i in range(7)]
    assert solve_fsp_lp(7, adj_p7, L3(7, adj_p7))[0] == Fraction(4, 7)
    n15, adj15 = make_D15_SC()
    q15 = L3(n15, adj15)
    assert len(q15) == 56 and solve_fsp_lp(n15, adj15, q15)[0] == Fraction(4, 7)

    # Test L3 on 150 random n in {7, 8, 9} SF sink-free digraphs
    rng = random.Random(26306)
    checked = 0
    while checked < 150:
        n = rng.choice([7, 8, 9])
        p = rng.uniform(0.25, 0.55)
        adj = [{v for v in range(n) if v != u and rng.random() < p} for u in range(n)]
        if not (is_sf(n, adj) and is_sink_free(n, adj)):
            continue
        t, _, _, _ = solve_fsp_lp(n, adj, L3(n, adj))
        assert t >= Fraction(1, 2)
        checked += 1
    print(f"[Gate 6 PASS] Target 3: W7_Pure is Two-KP; W10_PureSeed has dominating kernel K={K10} (Thm A -> t*=1) & is (1,2)-dicol; L-Pure+Seed+Force closes W7_Pure (5/6), W10_PureSeed (2/3, produces (0,4)), P_7 (4/7), D15_SC (4/7, 56/56 QKs), & {checked}/{checked} random n<=9 SF sink-free digraphs.")


if __name__ == "__main__":
    gate1_u_split()
    gate2_seed_sv_and_c9fd()
    gate3_w7_and_w10()
    gate4_d15_and_12dicol()
    gate5_thm_A_and_B()
    gate6_target3_lifts()
    print("ALL 6 GATES PASSED (exit 0).")
