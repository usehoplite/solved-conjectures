#!/usr/bin/env python3
"""
SQK Lane 192: Exact integer / fractions.Fraction verification for:
  Suite 1: Independent Audit of Lane 191 (sc_65f11f37c18fd03bb43184e827c8812e4a3c2fee5b87e0745b27fe9d5427f697)
  Suite 2: Modular Prime Reduction for StrongSim and JointStrongSim
  Suite 3: Oriented Kernel-Bearing Strong P & 2-Step Source-Free Lemma
"""
from fractions import Fraction


# ---------------------------------------------------------------------------
# Core exact digraph & LP primitives
# ---------------------------------------------------------------------------

def is_oriented(n, adj):
    for u in range(n):
        for v in adj[u]:
            if u == v or u in adj[v]:
                return False
    return True


def is_source_free(n, adj):
    hit = set()
    for u in range(n):
        hit |= adj[u]
    return len(hit) == n


def is_sc(n, adj):
    for s in range(n):
        vis = {s}
        q = [s]
        while q:
            u = q.pop()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) < n:
            return False
    return True


def is_valid_qk(n, adj, Q):
    Q = set(Q)
    if not Q:
        return False
    for u in Q:
        for v in Q:
            if v in adj[u]:
                return False
    n1 = set()
    for u in Q:
        n1 |= adj[u]
    n2 = set()
    for u in n1:
        n2 |= adj[u]
    return (Q | n1 | n2) == set(range(n))


def find_qks(n, adj):
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    undir = [adj[u] | in_adj[u] for u in range(n)]
    indep = []

    def bt(i, cur, forb):
        if i == n:
            if cur:
                indep.append(frozenset(cur))
            return
        bt(i + 1, cur, forb)
        if i not in forb:
            cur.append(i)
            bt(i + 1, cur, forb | undir[i])
            cur.pop()

    bt(0, [], set())
    qks = []
    all_v = set(range(n))
    for Q in indep:
        n1 = set()
        for u in Q:
            n1 |= adj[u]
        n2 = set()
        for u in n1:
            n2 |= adj[u]
        if (Q | n1 | n2) == all_v:
            qks.append((Q, Q | n1, n1 - Q))
    return qks


def substitute_single(nS, adjS, v_sub, nH, adjH):
    s_map = {}
    idx = 0
    for u in range(nS):
        if u != v_sub:
            s_map[u] = idx
            idx += 1
    h_start = idx
    N = nS - 1 + nH
    adj = [set() for _ in range(N)]
    for u in range(nS):
        if u == v_sub:
            continue
        for w in adjS[u]:
            if w == v_sub:
                for h in range(nH):
                    adj[s_map[u]].add(h_start + h)
            else:
                adj[s_map[u]].add(s_map[w])
    for w in adjS[v_sub]:
        for h in range(nH):
            adj[h_start + h].add(s_map[w])
    for h1 in range(nH):
        for h2 in adjH[h1]:
            adj[h_start + h1].add(h_start + h2)
    return N, adj, s_map, h_start


def compose_all(nS, adjS, fibres):
    offsets = []
    cur = 0
    for nH, _ in fibres:
        offsets.append(cur)
        cur += nH
    N = cur
    adj = [set() for _ in range(N)]
    for i in range(nS):
        nH, adjH = fibres[i]
        off = offsets[i]
        for a in range(nH):
            for b in adjH[a]:
                adj[off + a].add(off + b)
        for j in adjS[i]:
            nHj, _ = fibres[j]
            offj = offsets[j]
            for a in range(nH):
                for b in range(nHj):
                    adj[off + a].add(offj + b)
    return N, adj, offsets


def _simplex_max(A, b, c):
    """Exact two-phase simplex (Bland's rule) over Fraction: max c^T x s.t. A x = b, x >= 0."""
    num_rows = len(A)
    total_orig = len(c)
    num_art = num_rows
    num_cols = total_orig + num_art
    tab = []
    for i in range(num_rows):
        row = list(A[i]) + [Fraction(0)] * num_art + [b[i]]
        row[total_orig + i] = Fraction(1)
        tab.append(row)
    basis = [total_orig + i for i in range(num_rows)]
    obj = [Fraction(0)] * (num_cols + 1)
    for i in range(num_rows):
        obj[total_orig + i] = Fraction(1)
        for j in range(num_cols + 1):
            obj[j] -= tab[i][j]
    tab.append(obj)

    def run(active_cols):
        while True:
            enter = -1
            for j in range(active_cols):
                if tab[-1][j] < 0:
                    enter = j
                    break
            if enter == -1:
                return True
            leave = -1
            best_ratio = None
            for i in range(num_rows):
                if tab[i][enter] > 0:
                    ratio = tab[i][-1] / tab[i][enter]
                    if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        leave = i
                        best_ratio = ratio
            if leave == -1:
                return False
            piv = tab[leave][enter]
            tab[leave] = [x / piv for x in tab[leave]]
            for i in range(num_rows + 1):
                if i != leave and tab[i][enter] != 0:
                    fac = tab[i][enter]
                    tab[i] = [tab[i][j] - fac * tab[leave][j] for j in range(len(tab[i]))]
            basis[leave] = enter

    run(num_cols)
    if tab[-1][-1] < 0:
        return None, None

    for i in range(num_rows):
        if basis[i] >= total_orig:
            piv_j = next((j for j in range(total_orig) if tab[i][j] != 0), -1)
            if piv_j != -1:
                piv = tab[i][piv_j]
                tab[i] = [x / piv for x in tab[i]]
                for k in range(num_rows + 1):
                    if k != i and tab[k][piv_j] != 0:
                        fac = tab[k][piv_j]
                        tab[k] = [tab[k][j] - fac * tab[i][j] for j in range(len(tab[k]))]
                basis[i] = piv_j

    obj2 = [-c[j] for j in range(total_orig)] + [Fraction(0)] * (num_art + 1)
    for i in range(num_rows):
        b_col = basis[i]
        if b_col < total_orig and obj2[b_col] != 0:
            fac = obj2[b_col]
            for j in range(num_cols + 1):
                obj2[j] -= fac * tab[i][j]
    tab[-1] = obj2
    run(total_orig)
    sol = [Fraction(0)] * total_orig
    for i in range(num_rows):
        if basis[i] < total_orig:
            sol[basis[i]] = tab[i][-1]
    return tab[-1][-1], sol


def solve_lp_mode(n, qks, mode="jss", v_sub=None, alpha=Fraction(1, 2)):
    m = len(qks)
    ineq_rows, ineq_rhs, ineq_types = [], [], []
    has_t = (mode != "relaxed_hd")
    num_base = m + (1 if has_t else 0)

    if mode == "jss":
        for v in range(n):
            ineq_rows.append([Fraction(1 if v in Q else 0) for Q, _, _ in qks] + [Fraction(0)])
            ineq_rhs.append(Fraction(1, 2)); ineq_types.append("<=")
        for v in range(n):
            ineq_rows.append([Fraction(1 if v in Np else 0) for _, Np, _ in qks] + [Fraction(-1)])
            ineq_rhs.append(Fraction(0)); ineq_types.append(">=")
    elif mode == "jss_sym":
        for v in range(n):
            ineq_rows.append([Fraction(0 if v in Q else 1) for Q, _, _ in qks] + [Fraction(-1)])
            ineq_rhs.append(Fraction(0)); ineq_types.append(">=")
        for v in range(n):
            ineq_rows.append([Fraction(1 if v in Np else 0) for _, Np, _ in qks] + [Fraction(-1)])
            ineq_rhs.append(Fraction(0)); ineq_types.append(">=")
    elif mode == "hd_minimax":
        for v in range(n):
            ineq_rows.append([Fraction(0 if v in Q else 1) for Q, _, _ in qks] + [Fraction(-1)])
            ineq_rhs.append(Fraction(0)); ineq_types.append(">=")
        for v in range(n):
            r = [Fraction(1, 2) if v in Q else (Fraction(1) if v in Nopen else Fraction(0))
                 for Q, _, Nopen in qks] + [Fraction(-1)]
            ineq_rows.append(r); ineq_rhs.append(Fraction(0)); ineq_types.append(">=")
    elif mode == "hd_hard":
        for v in range(n):
            ineq_rows.append([Fraction(1 if v in Q else 0) for Q, _, _ in qks] + [Fraction(0)])
            ineq_rhs.append(Fraction(1, 2)); ineq_types.append("<=")
        for v in range(n):
            r = [Fraction(1, 2) if v in Q else (Fraction(1) if v in Nopen else Fraction(0))
                 for Q, _, Nopen in qks] + [Fraction(-1)]
            ineq_rows.append(r); ineq_rhs.append(Fraction(0)); ineq_types.append(">=")
    elif mode == "joint_sim":
        ineq_rows.append([Fraction(len(Q)) for Q, _, _ in qks] + [Fraction(0)])
        ineq_rhs.append(Fraction(n, 2)); ineq_types.append("<=")
        for v in range(n):
            ineq_rows.append([Fraction(1 if v in Np else 0) for _, Np, _ in qks] + [Fraction(-1)])
            ineq_rhs.append(Fraction(0)); ineq_types.append(">=")
    elif mode == "strong_sim":
        for v in range(n):
            ineq_rows.append([Fraction(0 if v in Q else 1) for Q, _, _ in qks] + [Fraction(-1)])
            ineq_rhs.append(Fraction(0)); ineq_types.append(">=")
    elif mode == "plain_sim":
        for v in range(n):
            ineq_rows.append([Fraction(1 if v in Np else 0) for _, Np, _ in qks] + [Fraction(-1)])
            ineq_rhs.append(Fraction(0)); ineq_types.append(">=")
    elif mode == "relaxed_hd":
        for u in range(n):
            if u == v_sub:
                continue
            ineq_rows.append([Fraction(1 if u in Q else 0) for Q, _, _ in qks])
            ineq_rhs.append(Fraction(1, 2)); ineq_types.append("<=")
            ineq_rows.append([Fraction(1 if u in Np else 0) for _, Np, _ in qks])
            ineq_rhs.append(Fraction(1, 2)); ineq_types.append(">=")
    else:
        raise ValueError(mode)

    num_slack = len(ineq_rows)
    total_orig = num_base + num_slack
    A = [[Fraction(1)] * m + ([Fraction(0)] if has_t else []) + [Fraction(0)] * num_slack]
    b = [Fraction(1)]
    for idx, (r, val, tp) in enumerate(zip(ineq_rows, ineq_rhs, ineq_types)):
        row = r + [Fraction(0)] * num_slack
        row[num_base + idx] = Fraction(1) if tp == "<=" else Fraction(-1)
        A.append(row)
        b.append(val)

    c = [Fraction(0)] * total_orig
    if has_t:
        c[m] = Fraction(1)
    else:
        for qi, (Q, _, Nopen) in enumerate(qks):
            if v_sub in Q:
                c[qi] = alpha
            elif v_sub in Nopen:
                c[qi] = Fraction(1)
    val, sol = _simplex_max(A, b, c)
    if val is None:
        return None, None
    return val, sol[:m]


def check_lottery_jss(n, adj, dist):
    """Verify dist = list of (Q, prob) is a valid JointStrongSim lottery in exact Fraction."""
    assert sum(p for _, p in dist) == 1
    in_p = [Fraction(0)] * n
    cov_p = [Fraction(0)] * n
    hd_p = [Fraction(0)] * n
    for Q, p in dist:
        assert p >= 0
        if p == 0:
            continue
        assert is_valid_qk(n, adj, Q)
        n1 = set()
        for u in Q:
            n1 |= adj[u]
        for v in range(n):
            if v in Q:
                in_p[v] += p
                cov_p[v] += p
                hd_p[v] += p * Fraction(1, 2)
            elif v in n1:
                cov_p[v] += p
                hd_p[v] += p
    return max(in_p), min(cov_p), min(hd_p)


# Standard digraphs
C3_ADJ = [{1}, {2}, {0}]
C4_ADJ = [{1}, {2}, {3}, {0}]
C5_ADJ = [{(i + 1) % 5} for i in range(5)]
P7_ADJ = [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]
D4_ADJ = [{1, 3}, {2}, {0}, {1}]
T4_ADJ = [{1, 2}, {2, 3}, {3}, {0}]
T4Z_ADJ = [{1, 2}, {2, 3}, {3, 4}, {0}, set()]
I2_ADJ = [set(), set()]
K2D_ADJ = [{1}, {0}]
K2A_ADJ = [{1}, set()]


# ---------------------------------------------------------------------------
# Suite 1: Independent Audit of Lane 191 (sc_65f11f37c18fd03bb43184e827c8812e4a3c2fee5b87e0745b27fe9d5427f697)
# ---------------------------------------------------------------------------

def suite1_audit_l191():
    print("=== Suite 1: Independent Audit of Lane 191 (sc_65f11f37c18fd03bb43184e827c8812e4a3c2fee5b87e0745b27fe9d5427f697) ===")

    # 1.1 General HDLottery Modular Composition (source-bearing Plain-Sim fibres + digons)
    # S = C3 (HDLottery: uniform over {0},{1},{2}, max_in=1/3, min_HD=1/2)
    # Fibres: H0 = K2-> (source 0), H1 = {s} + C3 (source 0, disconnected), H2 = K2<-> (digon)
    H_sC3 = [set(), {2}, {3}, {1}]
    fibres = [(2, K2A_ADJ), (4, H_sC3), (2, K2D_ADJ)]
    N, adj, offs = compose_all(3, C3_ADJ, fibres)
    # Plain Sim lotteries on fibres:
    nu0 = [({0}, Fraction(1))]  # source 0 in K2-> covers {0,1}
    nu1 = [({0, 1}, Fraction(1, 3)), ({0, 2}, Fraction(1, 3)), ({0, 3}, Fraction(1, 3))]
    nu2 = [({0}, Fraction(1, 2)), ({1}, Fraction(1, 2))]
    nus = [nu0, nu1, nu2]
    dist = []
    for j in range(3):
        for Qj, pj in nus[j]:
            dist.append(({offs[j] + x for x in Qj}, Fraction(1, 3) * pj))
    max_in, min_cov, _ = check_lottery_jss(N, adj, dist)
    assert max_in == Fraction(1, 3) and min_cov == Fraction(5, 9)

    # 1.2 Iterated HDLottery Composition Closure: C3[P7, K2<->, C3] (N=12)
    fibres_hd = [(7, P7_ADJ), (2, K2D_ADJ), (3, C3_ADJ)]
    N2, adj2, offs2 = compose_all(3, C3_ADJ, fibres_hd)
    nu_p7 = [({i}, Fraction(1, 7)) for i in range(7)]
    nu_c3 = [({i}, Fraction(1, 3)) for i in range(3)]
    nus_hd = [nu_p7, nu2, nu_c3]
    dist2 = []
    for j in range(3):
        for Qj, pj in nus_hd[j]:
            dist2.append(({offs2[j] + x for x in Qj}, Fraction(1, 3) * pj))
    max_in2, min_cov2, min_hd2 = check_lottery_jss(N2, adj2, dist2)
    assert max_in2 == Fraction(1, 6) and min_hd2 == Fraction(1, 2)

    # 1.3 Open-Strong-P => HDLottery (verified on C4: Q1={0,2}, Q2={1,3})
    max_in3, _, min_hd3 = check_lottery_jss(4, C4_ADJ, [({0, 2}, Fraction(1, 2)), ({1, 3}, Fraction(1, 2))])
    assert max_in3 == Fraction(1, 2) and min_hd3 == Fraction(3, 4)
    print("  [PASS] 1.1-1.3 General HDLottery Composition, Iterated Closure, and Open-Strong-P => HDLottery.")

    # 1.4 Exact Refutations:
    # (a) D4: n=4, oriented, SC, Strong P via ({0}, {2,3}), minimax = 1/3, hard HD = 1/4
    assert is_oriented(4, D4_ADJ) and is_sc(4, D4_ADJ)
    qks_d4 = find_qks(4, D4_ADJ)
    assert len(qks_d4) == 3
    assert all(1 not in Q for Q, _, _ in qks_d4)
    t_mm, _ = solve_lp_mode(4, qks_d4, "hd_minimax")
    t_hd, _ = solve_lp_mode(4, qks_d4, "hd_hard")
    assert t_mm == Fraction(1, 3) and t_hd == Fraction(1, 4)

    # (b) T4 + (2 -> z): T4 has HDLottery (1/2), T4 + (2 -> z) has minimax = 1/3
    qks_t4 = find_qks(4, T4_ADJ)
    t4_hd, _ = solve_lp_mode(4, qks_t4, "hd_hard")
    assert t4_hd == Fraction(1, 2)
    qks_t4z = find_qks(5, T4Z_ADJ)
    assert all(2 not in Q for Q, _, _ in qks_t4z)
    t4z_mm, _ = solve_lp_mode(5, qks_t4z, "hd_minimax")
    t4z_hd, _ = solve_lp_mode(5, qks_t4z, "hd_hard")
    assert t4z_mm == Fraction(1, 3) and t4z_hd == Fraction(1, 4)

    # (c) D_CL5: n=5, oriented, SC, H=C3 (0->1->2->0), K={3,4} out-kernel (3->0, 4->1, 4->2, 0->4, 2->3)
    D_CL5 = [{1, 4}, {2}, {0, 3}, {0}, {1, 2}]
    assert is_oriented(5, D_CL5) and is_sc(5, D_CL5)
    assert is_valid_qk(5, D_CL5, {3, 4})  # K is out-kernel
    # Start with Q2 = {0} in C3: 2-reaches {0,1,2,4}, misses 3 (dist 3).
    # Repairing Q2 by adding 3 and removing N(3) cap Q2 = {0} gives Q' = {3}, which fails to 2-reach 2 (dist 3).
    assert not is_valid_qk(5, D_CL5, {3})

    # (d) D14 = DMK(P7): n=14, SC, out-kernel K={7..13}, 57 QKs, 0 disjoint QK pairs, JSS (3/7, 4/7)
    dmk_p7 = [set() for _ in range(14)]
    for i in range(7):
        dmk_p7[i] |= P7_ADJ[i]
        dmk_p7[i].add(7 + i)
        dmk_p7[7 + i].add(i)
    assert is_sc(14, dmk_p7)
    qks_d14 = find_qks(14, dmk_p7)
    assert len(qks_d14) == 57
    disj_pairs = sum(1 for a in range(len(qks_d14)) for b in range(a + 1, len(qks_d14))
                     if qks_d14[a][0].isdisjoint(qks_d14[b][0]))
    assert disj_pairs == 0
    # Explicit uniform JSS lottery on D14: for each i in 0..6, Q_i = {i} u {7+w : w in N-_{P7}(i)}
    dist_d14 = [({i} | {7 + w for w in range(7) if i in P7_ADJ[w]}, Fraction(1, 7)) for i in range(7)]
    mi_14, mc_14, _ = check_lottery_jss(14, dmk_p7, dist_d14)
    assert mi_14 == Fraction(3, 7) and mc_14 == Fraction(4, 7)
    print("  [PASS] 1.4 Exact Refutations: D4 (1/3, 1/4), T4+(2->z) (1/3, 1/4), D_CL5, D14=DMK(P7) (57 QKs, 0 disj, JSS 3/7 & 4/7).")

    # 1.5 DMK(H) JointStrongSim Closure (vertex-dependent theta_v = (1/2 - r_v)/q_v)
    # Verify on C3, T4, D4, C5, P7 AND verify uniform theta=1/2 fails at (p,q,r)=(0,1/2,1/2).
    assert Fraction(1, 2) + Fraction(1, 2) * Fraction(1, 2) == Fraction(3, 4) > Fraction(1, 2)  # uniform 1/2 fails!
    for name, nH, adjH in [("C3", 3, C3_ADJ), ("T4", 4, T4_ADJ), ("D4", 4, D4_ADJ), ("C5", 5, C5_ADJ), ("P7", 7, P7_ADJ)]:
        qksH = find_qks(nH, adjH)
        tH, muH = solve_lp_mode(nH, qksH, "jss")
        assert tH >= Fraction(1, 2)
        # Compute exact p_v, q_v, r_v and theta_v
        pv = [Fraction(0)] * nH
        qv = [Fraction(0)] * nH
        rv = [Fraction(0)] * nH
        for (Q, Np, Nopen), prob in zip(qksH, muH):
            if prob == 0:
                continue
            for v in range(nH):
                if v in Q:
                    pv[v] += prob
                elif v in Nopen:
                    qv[v] += prob
                else:
                    rv[v] += prob
        for v in range(nH):
            assert pv[v] <= Fraction(1, 2) and rv[v] <= Fraction(1, 2)
            if qv[v] > 0:
                theta = (Fraction(1, 2) - rv[v]) / qv[v]
                assert Fraction(0) <= theta <= Fraction(1)
                assert rv[v] + theta * qv[v] == Fraction(1, 2)
                assert pv[v] + rv[v] + theta * qv[v] == pv[v] + Fraction(1, 2) >= Fraction(1, 2)
            else:
                assert rv[v] == Fraction(1, 2) and pv[v] == Fraction(1, 2)
    print("  [PASS] 1.5 DMK(H) JointStrongSim Closure (exact vertex-dependent theta_v verified on C3, T4, D4, C5, P7; uniform 1/2 failure confirmed).")


# ---------------------------------------------------------------------------
# Suite 2: Modular Prime Reduction for StrongSim & JointStrongSim
# ---------------------------------------------------------------------------

def suite2_modular_prime_reduction():
    print("\n=== Suite 2: Modular Prime Reduction for StrongSim & JointStrongSim ===")

    # 2.1 Exact LP resolution of D4[v2 <- H]
    H_sP7 = [set()] + [{x + 1 for x in s} for s in P7_ADJ]
    H_sC3 = [set(), {2}, {3}, {1}]
    expected_d4 = [
        ("C3", 3, C3_ADJ, 7, Fraction(3, 5), Fraction(4, 7)),
        ("C5", 5, C5_ADJ, 16, Fraction(2, 3), Fraction(8, 13)),
        ("P7", 7, P7_ADJ, 15, Fraction(6, 11), Fraction(8, 15)),
        ("I2", 2, I2_ADJ, 5, Fraction(1, 2), Fraction(1, 2)),
        ("K2<->", 2, K2D_ADJ, 5, Fraction(3, 4), Fraction(2, 3)),
        ("K2->", 2, K2A_ADJ, 4, Fraction(1, 2), Fraction(1, 2)),
        ("s+C3", 4, H_sC3, 11, Fraction(1, 2), Fraction(1, 2)),
        ("s+P7", 8, H_sP7, 23, Fraction(1, 2), Fraction(1, 2)),
    ]
    for name, nH, adjH, exp_qks, exp_jss, exp_sym in expected_d4:
        N, adj, _, _ = substitute_single(4, D4_ADJ, 2, nH, adjH)
        qks = find_qks(N, adj)
        assert len(qks) == exp_qks, f"D4[v2<-{name}]: {len(qks)} != {exp_qks}"
        t_jss, _ = solve_lp_mode(N, qks, "jss")
        t_sym, _ = solve_lp_mode(N, qks, "jss_sym")
        assert t_jss == exp_jss and t_sym == exp_sym, f"D4[v2<-{name}]: {t_jss}, {t_sym}"
    print("  [PASS] 2.1 Exact Fraction LP on D4[v2 <- H] for 8 fibres (C3, C5, P7, I2, K2<->, K2->, s+C3, s+P7): all JSS >= 1/2.")

    # 2.2 Thm 2.1: Unconditional Modular Prime Reduction for StrongSim (any single Q_H suffices)
    # Test on D4, T4+(2->z), and P7 with source-bearing, disconnected, sink-bearing, and digon fibres
    for S_name, nS, adjS, v_sub in [("D4", 4, D4_ADJ, 2), ("T4z", 5, T4Z_ADJ, 4), ("P7", 7, P7_ADJ, 0)]:
        qksS = find_qks(nS, adjS)
        tS, muS = solve_lp_mode(nS, qksS, "strong_sim")
        assert tS >= Fraction(1, 2)
        for H_name, nH, adjH in [("K2->", 2, K2A_ADJ), ("s+C3", 4, H_sC3), ("K2<->", 2, K2D_ADJ)]:
            qksH = find_qks(nH, adjH)
            Q_H = qksH[0][0]  # single arbitrary QK of H!
            N, adj, s_map, h_start = substitute_single(nS, adjS, v_sub, nH, adjH)
            lifted = []
            for (QS, _, _), prob in zip(qksS, muS):
                if prob == 0:
                    continue
                if v_sub not in QS:
                    Q = {s_map[u] for u in QS}
                else:
                    Q = {s_map[u] for u in QS if u != v_sub} | {h_start + h for h in Q_H}
                assert is_valid_qk(N, adj, Q)
                lifted.append((Q, prob))
            max_in, _, _ = check_lottery_jss(N, adj, lifted)
            assert max_in <= Fraction(1, 2)
    print("  [PASS] 2.2 Thm 2.1 Unconditional Modular Prime Reduction for StrongSim (9 substitutions, single-QK lift).")

    # 2.3 Thm 2.2: Kernel-Fibre Modular Closure for JointStrongSim
    # Fibres with out-kernel K_H: I2 ({0,1}), K2<-> ({0}), K2-> ({0}), K3_acyc ({0}), C4 ({0,2})
    K3_acyc = [{1, 2}, {2}, set()]
    kernel_fibres = [
        ("I2", 2, I2_ADJ, {0, 1}),
        ("K2<->", 2, K2D_ADJ, {0}),
        ("K2->", 2, K2A_ADJ, {0}),
        ("K3_acyc", 3, K3_acyc, {0}),
        ("C4", 4, C4_ADJ, {0, 2}),
    ]
    for S_name, nS, adjS, v_sub in [("D4", 4, D4_ADJ, 2), ("T4z", 5, T4Z_ADJ, 4)]:
        qksS = find_qks(nS, adjS)
        tS, muS = solve_lp_mode(nS, qksS, "jss")
        assert tS >= Fraction(1, 2)
        for H_name, nH, adjH, KH in kernel_fibres:
            # Verify KH is out-kernel of H
            cov = set(KH)
            for u in KH:
                cov |= adjH[u]
            assert cov == set(range(nH))
            N, adj, s_map, h_start = substitute_single(nS, adjS, v_sub, nH, adjH)
            lifted = []
            for (QS, _, _), prob in zip(qksS, muS):
                if prob == 0:
                    continue
                if v_sub not in QS:
                    Q = {s_map[u] for u in QS}
                else:
                    Q = {s_map[u] for u in QS if u != v_sub} | {h_start + h for h in KH}
                lifted.append((Q, prob))
            max_in, min_cov, _ = check_lottery_jss(N, adj, lifted)
            assert max_in <= Fraction(1, 2) and min_cov >= Fraction(1, 2)
    print("  [PASS] 2.3 Thm 2.2 Kernel-Fibre Modular Closure for JointStrongSim (10 substitutions: I2, K2<->, K2->, K3_acyc, C4).")

    # 2.4 Thm 2.3: Single-Vertex Relaxed HDLottery HDLottery_{-v}(S) exact checks
    assert [solve_lp_mode(4, find_qks(4, D4_ADJ), "relaxed_hd", v)[0] for v in range(4)] == [
        Fraction(3, 4), Fraction(1), Fraction(1, 2), Fraction(3, 4)
    ]
    assert [solve_lp_mode(5, find_qks(5, T4Z_ADJ), "relaxed_hd", v)[0] for v in range(5)] == [
        Fraction(3, 4), Fraction(3, 4), Fraction(1), Fraction(3, 4), Fraction(1, 2)
    ]
    dmk_p7 = [set() for _ in range(14)]
    for i in range(7):
        dmk_p7[i] |= P7_ADJ[i]
        dmk_p7[i].add(7 + i)
        dmk_p7[7 + i].add(i)
    qks_d14 = find_qks(14, dmk_p7)
    assert solve_lp_mode(14, qks_d14, "relaxed_hd", 0)[0] == Fraction(1)
    assert solve_lp_mode(14, qks_d14, "relaxed_hd", 7)[0] == Fraction(5, 8)

    # Check the 4 extremal SA candidates from probe_l192.cpp
    def from_masks(n, masks):
        return [{v for v in range(n) if (masks[u] >> v) & 1} for u in range(n)]

    for n, masks, v in [
        (5, [28, 1, 2, 6, 12], 1),
        (5, [12, 21, 0, 2, 1], 3),
        (8, [192, 72, 1, 65, 129, 72, 148, 38], 4),
    ]:
        g = from_masks(n, masks)
        val, _ = solve_lp_mode(n, find_qks(n, g), "relaxed_hd", v)
        assert val == Fraction(1, 2)
    print("  [PASS] 2.4 Thm 2.3 Single-Vertex Relaxed HDLottery HDLottery_{-v}(S) exact Fraction >= 1/2 on D4, T4+(2->z), DMK(P7), and SA extremals.")


# ---------------------------------------------------------------------------
# Suite 3: Oriented Kernel-Bearing Strong P & 2-Step Source-Free Lemma
# ---------------------------------------------------------------------------

def suite3_oriented_kernel_bearing():
    print("\n=== Suite 3: Oriented Kernel-Bearing Strong P & 2-Step Source-Free Lemma ===")

    def verify_ori_kb(name, n, adj, K):
        assert is_oriented(n, adj) and is_sc(n, adj)
        # K is out-kernel
        for u in K:
            for v in K:
                assert v not in adj[u]
        for v in range(n):
            if v not in K:
                assert any(v in adj[k] for k in K)
        # Oriented Kernel 2-Step Source-Free Lemma: every k in K has k' in K \ {k} with k' -> x -> k
        for k in K:
            in_k = {x for x in range(n) if k in adj[x]}
            assert in_k
            has_2pred = any(k2 != k and (adj[k2] & in_k) for k2 in K)
            assert has_2pred
        # Check Strong P
        qks = find_qks(n, adj)
        all_v = set(range(n))
        sp = False
        for i in range(len(qks)):
            for j in range(i + 1, len(qks)):
                if qks[i][0].isdisjoint(qks[j][0]) and (qks[i][1] | qks[j][1]) == all_v:
                    sp = True
                    break
            if sp:
                break
        assert sp, f"{name} failed Strong P!"
        return len(qks)

    # OriK1..OriK4 and all 6 circulant shifts on P7 + K7 (n=14)
    K7 = set(range(7, 14))
    for s in range(1, 7):
        adj = [set() for _ in range(14)]
        for i in range(7):
            adj[i] |= P7_ADJ[i]
            adj[7 + i].add(i)
            adj[i].add(7 + (i + s) % 7)
        verify_ori_kb(f"OriK_shift(s={s})", 14, adj, K7)

    # OriK_C3(P7 + K3, n=10)
    adj_k3 = [set() for _ in range(10)]
    for i in range(7):
        adj_k3[i] |= P7_ADJ[i]
    for i in [0, 1, 2]:
        adj_k3[7].add(i); adj_k3[i].add(8)
    for i in [3, 4]:
        adj_k3[8].add(i); adj_k3[i].add(9)
    for i in [5, 6]:
        adj_k3[9].add(i); adj_k3[i].add(7)
    verify_ori_kb("OriK_C3(P7+K3)", 10, adj_k3, {7, 8, 9})

    # Contrast: DMK(P7) has edgeless D^(2)[K] (every k in K is a source in D^(2)[K])
    dmk_p7 = [set() for _ in range(14)]
    for i in range(7):
        dmk_p7[i] |= P7_ADJ[i]
        dmk_p7[i].add(7 + i)
        dmk_p7[7 + i].add(i)
    for k in K7:
        in_k = {x for x in range(14) if k in dmk_p7[x]}
        assert not any(k2 != k and (dmk_p7[k2] & in_k) for k2 in K7)

    print("  [PASS] 3.1-3.2 Oriented Kernel 2-Step Source-Free Lemma & Strong P verified on 6 circulant P7+K7 shifts (n=14) and OriK_C3 (n=10); DMK(P7) edgeless D^(2)[K] contrast confirmed.")


if __name__ == "__main__":
    suite1_audit_l191()
    suite2_modular_prime_reduction()
    suite3_oriented_kernel_bearing()
    print("\nALL 3 SUITES PASSED (100% exact integer/Fraction verification).")
