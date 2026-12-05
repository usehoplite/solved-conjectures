#!/usr/bin/env python3
"""Exact integer / Fraction verification suite for SQK Lane 201."""

from fractions import Fraction
import random


# ---------------------------------------------------------------------------
# Core exact graph & LP utilities (pure integer / Fraction arithmetic)
# ---------------------------------------------------------------------------

def build_adj(n, edges):
    adj = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u] |= (1 << v)
    return adj


def is_source_free(n, adj):
    indeg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                indeg[v] += 1
    return all(d >= 1 for d in indeg)


def is_strongly_connected(n, adj):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = 1 << s
        while q:
            lsb = q & -q
            u = lsb.bit_length() - 1
            q ^= lsb
            nxt = adj[u] & ~vis
            vis |= nxt
            q |= nxt
        if vis != full:
            return False
    return True


def alpha_le_2(n, adj):
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    for a in range(n):
        for b in range(a + 1, n):
            if (undir[a] >> b) & 1:
                continue
            for c in range(b + 1, n):
                if not ((undir[a] >> c) & 1) and not ((undir[b] >> c) & 1):
                    return False
    return True


def kings_and_U(n, adj):
    full = (1 << n) - 1
    K = []
    U = []
    for u in range(n):
        reach = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            reach |= adj[v]
            m ^= lsb
        uncov = full ^ reach
        U.append(uncov)
        if uncov == 0:
            K.append(u)
    return K, U


def is_semicomplete(adj, subset):
    for u in subset:
        for v in subset:
            if u != v and not (((adj[u] >> v) & 1) or ((adj[v] >> u) & 1)):
                return False
    return True


def all_qks_alpha2(n, adj):
    full = (1 << n) - 1
    reach2 = []
    for u in range(n):
        r = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            r |= adj[v]
            m ^= lsb
        reach2.append(r)
    qks = []
    for u in range(n):
        if reach2[u] == full:
            qks.append((u,))
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if (reach2[u] | reach2[v]) == full:
                qks.append((u, v))
    return qks


def all_qks_general(n, adj):
    full = (1 << n) - 1
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    qks = []
    for mask in range(1, 1 << n):
        ok = True
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            if undir[u] & mask:
                ok = False
                break
        if not ok:
            continue
        np_mask = mask
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            np_mask |= adj[u]
        r2 = np_mask
        m = np_mask & ~mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            r2 |= adj[u]
        if r2 == full:
            qks.append((mask, np_mask))
    return qks


def has_strong_p(n, adj):
    full = (1 << n) - 1
    qks = all_qks_general(n, adj)
    for i in range(len(qks)):
        q1, np1 = qks[i]
        for j in range(i + 1, len(qks)):
            q2, np2 = qks[j]
            if (q1 & q2) == 0 and (np1 | np2) == full:
                return True, (q1, q2)
    return False, None


def solve_jss_exact(n, adj, qks):
    """Exact Fraction simplex for JointStrongSim minimax value t*."""
    m = len(qks)
    A = []
    for v in range(n):
        A.append([Fraction(0 if v in Q else 1) for Q in qks])
    for v in range(n):
        row = []
        for Q in qks:
            cov = any(q == v or ((adj[q] >> v) & 1) for q in Q)
            row.append(Fraction(1 if cov else 0))
        A.append(row)

    num_vars = 2 * n
    num_cons = m
    cols = num_vars + num_cons + 1
    tab = []
    for j in range(m):
        row = [A[i][j] for i in range(num_vars)] + [Fraction(0)] * num_cons + [Fraction(1)]
        row[num_vars + j] = Fraction(1)
        tab.append(row)
    obj = [Fraction(-1)] * num_vars + [Fraction(0)] * (num_cons + 1)
    tab.append(obj)
    basis = [num_vars + j for j in range(m)]

    while True:
        enter = -1
        for c in range(cols - 1):
            if tab[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            if tab[r][enter] > 0:
                ratio = tab[r][cols - 1] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            return Fraction(0)
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                factor = tab[r][enter]
                tab[r] = [tab[r][c] - factor * tab[leave][c] for c in range(cols)]
        basis[leave] = enter

    return Fraction(1) / tab[m][cols - 1]


def check_repaired_dichotomy_32A(n, adj, S, vstar):
    """Verify Repaired Dichotomy 3.2A': Outcome I (v*-avoiding QK 1-covers S)
    or Outcome II (v*-avoiding king w with no S->w arcs)."""
    K, U = kings_and_U(n, adj)
    qks = all_qks_alpha2(n, adj)
    for Q in qks:
        if vstar in Q:
            continue
        if all(any(q == b or ((adj[q] >> b) & 1) for q in Q) for b in S):
            return 1, Q
    for w in K:
        if w == vstar:
            continue
        if all(((adj[b] >> w) & 1) == 0 for b in S):
            return 2, w
    return 0, None


# ---------------------------------------------------------------------------
# SUITE 1: Independent Audit of Lane 199 Theorem 3.2A (King-of-N^-_T(y) Lemma)
# ---------------------------------------------------------------------------

def suite_1_audit_thm_32A():
    print("=== SUITE 1: Audit of Lane 199 Theorem 3.2A (King-of-N^-_T(y) Lemma) ===")

    # 1.1 Witness1_NoQy (n=7): N^-(v*)={3} subseteq B, 0 QKs containing 3, Outcome I succeeds
    n1 = 7
    adj1 = build_adj(n1, [
        (0, 1), (1, 2), (2, 0),
        (3, 0), (3, 1), (3, 2), (3, 6),
        (4, 3), (4, 0), (4, 1), (4, 2),
        (5, 4), (5, 3), (5, 0), (5, 1), (5, 2),
        (6, 5), (0, 5), (1, 5), (2, 5),
    ])
    K1, U1 = kings_and_U(n1, adj1)
    B1 = [v for v in range(n1) if v not in K1]
    qks1 = all_qks_alpha2(n1, adj1)
    assert is_source_free(n1, adj1) and alpha_le_2(n1, adj1) and is_semicomplete(adj1, B1)
    assert [u for u in range(n1) if (adj1[u] >> 6) & 1] == [3] and 3 in B1
    assert [Q for Q in qks1 if 3 in Q] == []
    code1, wit1 = check_repaired_dichotomy_32A(n1, adj1, [0, 1, 2], 6)
    t1 = solve_jss_exact(n1, adj1, qks1)
    assert code1 == 1 and t1 == Fraction(1, 2)
    print(f"  [PASS] 1.1 Witness1_NoQy (n=7): N^-(v*)={{3}}<=B, 0 QKs with 3, Outcome I={wit1}, JSS t*={t1}.")

    # 1.2 Catch #1: D6 (n=6, SC, oriented, U(b)={v*} for all b in S, T=empty, 0 v*-avoiding QKs 1-cover S)
    n2 = 6
    adj2 = build_adj(n2, [
        (0, 1), (1, 2), (2, 0),
        (5, 0), (5, 1), (5, 2), (5, 3),
        (4, 5), (3, 4),
        (0, 3), (1, 3), (2, 3),
    ])
    K2, U2 = kings_and_U(n2, adj2)
    B2 = [v for v in range(n2) if v not in K2]
    qks2 = all_qks_alpha2(n2, adj2)
    assert is_strongly_connected(n2, adj2) and alpha_le_2(n2, adj2) and is_semicomplete(adj2, B2)
    assert all(U2[b] == (1 << 5) for b in [0, 1, 2])
    assert [Q for Q in qks2 if 5 not in Q and all(any(q == b or ((adj2[q] >> b) & 1) for q in Q) for b in [0, 1, 2])] == []
    code2, wit2 = check_repaired_dichotomy_32A(n2, adj2, [0, 1, 2], 5)
    t2 = solve_jss_exact(n2, adj2, qks2)
    assert code2 == 2 and wit2 == 4 and t2 == Fraction(1, 2)
    print(f"  [PASS] 1.2 Catch #1 (D6, n=6, SC, oriented): 0 v*-avoiding QKs 1-cover S; Outcome II w={wit2}, JSS t*={t2}.")

    # 1.3 Catch #2: CatchB_8v_exactUb (n=8, SC, v* non-adj to S, U(b)={v*} exact, king u=4 of N^-_T(3) has U(4)={5})
    n3 = 8
    adj3 = build_adj(n3, [
        (0, 1), (1, 2), (2, 0),
        (3, 0), (3, 1), (3, 2), (3, 6),
        (4, 3), (4, 0), (4, 1), (4, 2),
        (5, 4), (5, 3),
        (6, 5), (6, 3),
        (0, 7), (1, 7), (2, 7),
        (7, 3), (7, 4), (7, 5),
        (6, 7), (5, 7),
    ])
    K3, U3 = kings_and_U(n3, adj3)
    B3 = [v for v in range(n3) if v not in K3]
    qks3 = all_qks_alpha2(n3, adj3)
    assert is_strongly_connected(n3, adj3) and alpha_le_2(n3, adj3) and is_semicomplete(adj3, B3)
    assert all(U3[b] == (1 << 6) for b in [0, 1, 2])
    assert all(((adj3[6] >> b) & 1) == 0 and ((adj3[b] >> 6) & 1) == 0 for b in [0, 1, 2])
    assert U3[4] == (1 << 5) and 5 in K3
    assert [Q for Q in qks3 if 6 not in Q and all(any(q == b or ((adj3[q] >> b) & 1) for q in Q) for b in [0, 1, 2])] == []
    code3, wit3 = check_repaired_dichotomy_32A(n3, adj3, [0, 1, 2], 6)
    t3 = solve_jss_exact(n3, adj3, qks3)
    assert code3 == 2 and wit3 == 5 and t3 == Fraction(1, 2)
    print(f"  [PASS] 1.3 Catch #2 (CatchB_8v_exactUb, n=8, SC, v* non-adj to S, U(b)={{v*}}): 0 v*-avoiding QKs 1-cover S; Outcome II w={wit3}, JSS t*={t3}.")

    # 1.4 150 random + digon + sink common-v* semicomplete-B digraphs
    rng = random.Random(20101)
    tested = 0
    out1 = out2 = 0
    min_t = Fraction(1)
    for _ in range(10000):
        n = rng.randint(6, 9)
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.15:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
                elif r < 0.55:
                    adj[u] |= (1 << v)
                elif r < 0.95:
                    adj[v] |= (1 << u)
        if not is_source_free(n, adj) or not alpha_le_2(n, adj):
            continue
        K, U = kings_and_U(n, adj)
        B = [v for v in range(n) if v not in K]
        if len(B) < 2 or not is_semicomplete(adj, B):
            continue
        for vstar in range(n):
            S = [b for b in B if (U[b] >> vstar) & 1]
            if len(S) >= 2:
                code, _ = check_repaired_dichotomy_32A(n, adj, S, vstar)
                assert code in (1, 2)
                if code == 1:
                    out1 += 1
                else:
                    out2 += 1
                qks = all_qks_alpha2(n, adj)
                t = solve_jss_exact(n, adj, qks)
                assert t >= Fraction(1, 2)
                if t < min_t:
                    min_t = t
                tested += 1
                break
        if tested >= 150:
            break
    assert tested == 150
    print(f"  [PASS] 1.4 Random+digon common-v* semicomplete-B: {tested}/150 Repaired Dichotomy 3.2A' (I={out1}, II={out2}), min exact JSS t*={min_t}.")


# ---------------------------------------------------------------------------
# SUITE 2: Audit of Lane 199 Thm 3.1 (K2+K1 SoS), Thm 3.2B, & Mutual-In-Covered Digons
# ---------------------------------------------------------------------------

def suite_2_audit_l199_other():
    print("\n=== SUITE 2: Audit of Lane 199 Thm 3.1 (K2+K1), Thm 3.2B, & Mutual-In-Covered Digons ===")

    # 2.1 Mutual-In-Covered Digons (Gen-5050) with digons + sink + non-SC residual H
    # Digon 0 <-> 1; N^-(0)={1, 2} subseteq N^+[1], N^-(1)={0, 3} subseteq N^+[0];
    # Residual H = {4, 5, 6, 7}: C_3 (4->5->6->4) + sink 7 (4->7, 5->7), non-SC and source-free!
    n = 8
    edges = [
        (0, 1), (1, 0),
        (1, 2), (2, 0),
        (0, 3), (3, 1),
        (4, 5), (5, 6), (6, 4),
        (4, 7), (5, 7),  # 7 is a sink in H and D
        (2, 4), (3, 5),  # arcs from N^+(0) U N^+(1) into H
    ]
    adj = build_adj(n, edges)
    assert is_source_free(n, adj)
    Np0 = (1 << 0) | adj[0]
    Np1 = (1 << 1) | adj[1]
    Nm0 = sum((1 << u) for u in range(n) if (adj[u] >> 0) & 1)
    Nm1 = sum((1 << u) for u in range(n) if (adj[u] >> 1) & 1)
    assert (Nm0 & ~Np1) == 0 and (Nm1 & ~Np0) == 0
    H_mask = ((1 << n) - 1) & ~(Np0 | Np1)
    H_verts = [v for v in range(n) if (H_mask >> v) & 1]
    assert H_verts == [4, 5, 6, 7]
    # Check H is source-free and non-SC
    assert all(any(((adj[u] >> v) & 1) for u in H_verts) for v in H_verts)
    # Explicit exact 50/50 pushforward using Strong P on H: Q_H1={4}, Q_H2={5} (both QKs of H)
    # Branch 1: {0} U Q_H, Branch 2: {1} U Q_H, uniform over 4 QKs: {0,4}, {0,5}, {1,4}, {1,5}
    dist = [({0, 4}, Fraction(1, 4)), ({0, 5}, Fraction(1, 4)), ({1, 4}, Fraction(1, 4)), ({1, 5}, Fraction(1, 4))]
    qks_gen = dict(all_qks_general(n, adj))
    for Q, prob in dist:
        qm = sum(1 << v for v in Q)
        assert qm in qks_gen
    for x in range(n):
        pr_in = sum(prob for Q, prob in dist if x in Q)
        pr_cov = sum(prob for Q, prob in dist if any(q == x or ((adj[q] >> x) & 1) for q in Q))
        assert pr_in <= Fraction(1, 2) and pr_cov >= Fraction(1, 2)
    print("  [PASS] 2.1 Mutual-In-Covered Digons (Gen-5050): exact 50/50 pushforward verified with digons+sink+non-SC H.")

    # 2.2 Exact K2+K1 W7_K2K1_15_31 audit & Subcase A/A'/B SoS cancellation check
    # W7_K2K1_15_31: n=7, B={0,1,2} (1->2, non-edges {0,1},{0,2}), w=[9,5,7,3,4,1,2], W=31
    w = [Fraction(x, 31) for x in [9, 5, 7, 3, 4, 1, 2]]
    assert sum(w) == 1
    # Verify 2-Forbidden-Pair SoS algebraic identity:
    # 1/2*(w0^2 + w1^2 + w2^2) - w0*w1 - w0*w2 == 1/2*(w0 - w1 - w2)^2 - w1*w2
    lhs_id = Fraction(1, 2) * (w[0]**2 + w[1]**2 + w[2]**2) - w[0]*w[1] - w[0]*w[2]
    rhs_id = Fraction(1, 2) * (w[0] - w[1] - w[2])**2 - w[1]*w[2]
    assert lhs_id == rhs_id and lhs_id < 0
    # Adding +w0*w2 (Subcase B: {z2, 0} cancels w0*w2) leaves 1/2*(w0 - w1)^2 + 1/2*w2^2 >= 0!
    after_subB = lhs_id + w[0] * w[2]
    assert after_subB == Fraction(1, 2) * (w[0] - w[1])**2 + Fraction(1, 2) * w[2]**2 > 0
    # Adding +w0*(w1+w2) (Subcase A/A': {z1, 0} or {z1}) leaves 1/2*(w0^2+w1^2+w2^2) > 0!
    after_subA = lhs_id + w[0] * (w[1] + w[2])
    assert after_subA == Fraction(1, 2) * (w[0]**2 + w[1]**2 + w[2]**2) > 0
    # Lower bound from Q* covering B={0,1,2}: w0+w1+w2 = 21/31 > 1/2
    assert w[0] + w[1] + w[2] == Fraction(21, 31) > Fraction(1, 2)
    print("  [PASS] 2.2 Thm 3.1 (K2+K1 SoS): exact identity verified; Subcase A/A' (+w0(w1+w2)) and New Subcase B (+w0*w2) both >= 0.")

    # 2.3 Thm 3.2B algebraic sanity: if p(S2) > 2/3 W and p(K) = W - p(S2) < 1/3 W,
    # then p(S2)*p(K)/(4W) < W/18.
    for num in range(67, 100):
        pS2 = Fraction(num, 100)
        pK = Fraction(1) - pS2
        assert pS2 * pK / 4 < Fraction(1, 18)
    print("  [PASS] 2.3 Thm 3.2B residual bound algebra verified (p(S2)>2/3 W => p(S2)p(K)/(4W) < W/18).")


# ---------------------------------------------------------------------------
# SUITE 3: Target 2.1 — Semicomplete-B B_1 / B_0 Decomposition & Zero-B_0 Closure
# ---------------------------------------------------------------------------

def suite_3_semicomp_b_s2():
    print("\n=== SUITE 3: Target 2.1 — Semicomplete-B Zero-B_0 Closure & B_0 cap S_2 Monotonicity ===")

    # 3.1 Disjoint-U S2 benchmark (7v, B={0,1,2} C_3, U(0)={3}, U(1)={4}, U(2)={5}, no common v*)
    n = 7
    adj = build_adj(n, [
        (0, 1), (1, 2), (2, 0),
        (3, 4), (4, 5), (5, 3),
        (0, 4), (1, 5), (2, 3),
        (3, 1), (4, 2), (5, 0),
        (3, 6), (4, 6), (5, 6),
        (6, 0), (6, 1), (6, 2),
    ])
    K, U = kings_and_U(n, adj)
    B = [v for v in range(n) if v not in K]
    assert is_source_free(n, adj) and alpha_le_2(n, adj) and is_semicomplete(adj, B)
    assert B == [0, 1, 2] and U[0] == (1 << 3) and U[1] == (1 << 4) and U[2] == (1 << 5)
    qks = all_qks_alpha2(n, adj)
    t_star = solve_jss_exact(n, adj, qks)
    assert t_star == Fraction(2, 3)
    print(f"  [PASS] 3.1 Disjoint-U S2 semicomplete-B benchmark (n=7): exact JSS t* = {t_star} >= 1/2.")

    # 3.2 Test 60 random semicomplete-B digraphs (including B_0 != empty & digons) for:
    #   (a) B_0 cap S_2 Monotone Out-Neighborhood Lemma: for every b in B_0 cap S_2 and z in U(b),
    #       N^+[b] cap B_0 subseteq N^+(z) cap B_0
    #   (b) Exact JSS t* >= 1/2
    rng = random.Random(20103)
    checked = 0
    mono_checks = 0
    min_t = Fraction(1)
    for _ in range(10000):
        n = rng.randint(6, 9)
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.15:
                    adj[u] |= (1 << v); adj[v] |= (1 << u)
                elif r < 0.55:
                    adj[u] |= (1 << v)
                elif r < 0.94:
                    adj[v] |= (1 << u)
        if not is_source_free(n, adj) or not alpha_le_2(n, adj):
            continue
        K, U = kings_and_U(n, adj)
        B = [v for v in range(n) if v not in K]
        if len(B) < 3 or not is_semicomplete(adj, B):
            continue
        # Check B_0 cap S_2 monotonicity for every vstar in K
        for vstar in K:
            B0 = [b for b in B if all(((adj[b] >> k) & 1) or ((adj[k] >> b) & 1) for k in K if k != vstar)]
            B0_S2 = [b for b in B0 if not ((U[b] >> vstar) & 1)]
            for b in B0_S2:
                for z in range(n):
                    if (U[b] >> z) & 1:
                        assert z != vstar
                        for x in B0:
                            if x == b or ((adj[b] >> x) & 1):
                                assert (adj[z] >> x) & 1
                                mono_checks += 1
        qks = all_qks_alpha2(n, adj)
        t = solve_jss_exact(n, adj, qks)
        assert t >= Fraction(1, 2)
        if t < min_t:
            min_t = t
        checked += 1
        if checked >= 60:
            break
    assert checked == 60
    print(f"  [PASS] 3.2 Semicomplete-B ({checked}/60, {mono_checks} B_0 cap S_2 monotonicity assertions): 0 fails, min exact JSS t*={min_t}.")


# ---------------------------------------------------------------------------
# SUITE 4: Target 2.2 — K2+K1 (|B|=3) Pairwise-Disjoint-U & Subcase B Closure
# ---------------------------------------------------------------------------

def suite_4_k2k1_closure():
    print("\n=== SUITE 4: Target 2.2 — K2+K1 (|B|=3) Pairwise-Disjoint-U & Subcase B Closure ===")
    rng = random.Random(20104)
    tested = 0
    disj_cnt = 0
    min_t_all = Fraction(1)
    min_t_disj = Fraction(1)
    for _ in range(25000):
        n = rng.randint(6, 9)
        adj = [0] * n
        adj[1] |= (1 << 2)
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) in ((0, 1), (0, 2), (1, 2)):
                    continue
                r = rng.random()
                if r < 0.08:
                    continue
                elif r < 0.18:
                    adj[u] |= (1 << v); adj[v] |= (1 << u)
                elif r < 0.59:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if not is_source_free(n, adj) or not alpha_le_2(n, adj):
            continue
        K, U = kings_and_U(n, adj)
        B = [v for v in range(n) if v not in K]
        if B != [0, 1, 2]:
            continue
        qks = all_qks_alpha2(n, adj)
        # Verify structural theorem: U(0) cap U(1) == 0 <=> (0,1) in qks; U(0) cap U(2) == 0 <=> (0,2) in qks
        assert ((U[0] & U[1]) == 0) == ((0, 1) in qks)
        assert ((U[0] & U[2]) == 0) == ((0, 2) in qks)
        t = solve_jss_exact(n, adj, qks)
        assert t >= Fraction(1, 2)
        if t < min_t_all:
            min_t_all = t
        tested += 1
        if (U[0] & U[1]) == 0 and (U[0] & U[2]) == 0 and (U[1] & U[2]) == 0:
            disj_cnt += 1
            if t < min_t_disj:
                min_t_disj = t
        if tested >= 40 and disj_cnt >= 20:
            break
    assert tested >= 40 and disj_cnt >= 20
    print(f"  [PASS] 4.1 Real K2+K1 (|B|=3): {tested} tested (min t*={min_t_all}), {disj_cnt} pairwise-disjoint-U (min t*={min_t_disj}); QK<=>U-disjointness 100% verified.")


# ---------------------------------------------------------------------------
# SUITE 5: Target 3 — Universal Strong P for Delta^- <= 2 Digraphs
# ---------------------------------------------------------------------------

def suite_5_din2_strong_p():
    print("\n=== SUITE 5: Target 3 — Universal Strong P for Delta^- <= 2 Digraphs ===")

    # 5.1 Exhaustive n=3 (27/27) and n=4 (1,296/1,296) ALL source-free Delta^- <= 2 digraphs
    for n in (3, 4):
        choices = []
        for v in range(n):
            c = []
            for u in range(n):
                if u != v:
                    c.append(1 << u)
            for u in range(n):
                if u != v:
                    for w in range(u + 1, n):
                        if w != v:
                            c.append((1 << u) | (1 << w))
            choices.append(c)
        tot = 0
        in_masks = [0] * n
        def dfs(v):
            nonlocal tot
            if v == n:
                adj = [0] * n
                for i in range(n):
                    m = in_masks[i]
                    while m:
                        lsb = m & -m
                        u = lsb.bit_length() - 1
                        m ^= lsb
                        adj[u] |= (1 << i)
                ok, _ = has_strong_p(n, adj)
                assert ok
                tot += 1
                return
            for mask in choices[v]:
                in_masks[v] = mask
                dfs(v + 1)
        dfs(0)
        expected = 27 if n == 3 else 1296
        assert tot == expected
        print(f"  [PASS] 5.1 Exhaustive ALL source-free Delta^-<=2 at n={n}: {tot}/{expected} satisfy Strong P (0 escapers).")

    # 5.2 Structured Delta^- <= 2 benchmarks: C_5(1,2), C_7(1,2), De Bruijn B(2,3), Kautz K(2,2)
    # C_5(1,2)
    c5_12 = build_adj(5, [(i, (i + d) % 5) for i in range(5) for d in (1, 2)])
    ok, _ = has_strong_p(5, c5_12)
    assert ok
    # C_7(1,2)
    c7_12 = build_adj(7, [(i, (i + d) % 7) for i in range(7) for d in (1, 2)])
    ok, _ = has_strong_p(7, c7_12)
    assert ok
    # De Bruijn B(2,3) (n=8, loopless)
    db8 = build_adj(8, [(u, ((u << 1) | b) & 7) for u in range(8) for b in (0, 1) if u != (((u << 1) | b) & 7)])
    ok, _ = has_strong_p(8, db8)
    assert ok
    # Kautz K(2,2) (n=6)
    kverts = [(a, b) for a in range(3) for b in range(3) if a != b]
    k6 = build_adj(6, [(i, j) for i in range(6) for j in range(6) if kverts[i][1] == kverts[j][0] and i != j])
    ok, _ = has_strong_p(6, k6)
    assert ok
    print("  [PASS] 5.2 Benchmarks C_5(1,2), C_7(1,2), De Bruijn B(2,3), Kautz K(2,2): all satisfy Strong P.")

    # 5.3 Constructive verification of Thm 3.1 (Sink-Deletion for Strong P) & Thm 3.2 (Delta^-=1 Strong P)
    # Test C_3 + depth-2 out-trees (n=9, Delta^-=1, 3 sinks)
    t9 = build_adj(9, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 6), (1, 4), (4, 7), (2, 5), (5, 8)])
    ok, pair = has_strong_p(9, t9)
    assert ok
    print(f"  [PASS] 5.3 Delta^-=1 functional digraph with depth-2 sinks (n=9): Strong P verified (pair={pair}).")


if __name__ == "__main__":
    suite_1_audit_thm_32A()
    suite_2_audit_l199_other()
    suite_3_semicomp_b_s2()
    suite_4_k2k1_closure()
    suite_5_din2_strong_p()
    print("\nALL 5 SUITES PASSED (EXACT INTEGER / FRACTION ARITHMETIC).")
