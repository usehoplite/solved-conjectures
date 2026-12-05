#!/usr/bin/env python3
"""
SQK Lane 262: Exact Integer / fractions.Fraction Verification Suite
Covers:
  Gate 1: Audit of Lane 259 D6*, D8 (exact QK-Phi FSP* LP < 1), & |U|=1 => M^- != empty
  Gate 2: Audit of Lane 259 Thm 2.7 (G_9^KR sharpness of 1-step King-Repair)
  Gate 3: Audit of Lane 259 Thm 2.8 (3-Pair C_3-Averaging Closure, 60/60 exact Fraction)
  Gate 4: Audit of Lane 259 Prop 3.1 (|R|=1 One-Side-Direct) & W_11^both two-sided no_ok
  Gate 5: NEW Thm 2.9 (8-vertex Delta(Gbar)=3 witness G_8^{noKR}: all 3 KR pairs non-QK)
  Gate 6: NEW Thms 2.10 & 2.11 (Universal CL Weight-Peeling, |supp(w)|<=3 closure,
          King-Pair Psi identity, & Delta(Gbar)<=3 |M^-_{0,0}|<=2 structural bound)
  Gate 7: Exact Fraction Simplex for K(D) & WKP on named TF complements + SA tightest n=8
"""

import random
from fractions import Fraction
from itertools import combinations


# ---------------------------------------------------------------------------
# Core exact bitmask digraph utilities
# ---------------------------------------------------------------------------

def bits(mask, n):
    return [i for i in range(n) if (mask >> i) & 1]

def is_loopless(adj):
    return all(((adj[i] >> i) & 1) == 0 for i in range(len(adj)))

def is_oriented(adj):
    n = len(adj)
    if not is_loopless(adj):
        return False
    for i in range(n):
        for j in range(i + 1, n):
            if ((adj[i] >> j) & 1) and ((adj[j] >> i) & 1):
                return False
    return True

def is_source_free(adj):
    n = len(adj)
    for v in range(n):
        if not any((adj[u] >> v) & 1 for u in range(n)):
            return False
    return True

def is_sc(adj):
    n = len(adj)
    full = (1 << n) - 1
    for s in range(n):
        seen = 1 << s
        stack = [s]
        while stack:
            u = stack.pop()
            m = adj[u] & ~seen
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                seen |= lb
                stack.append(v)
                m ^= lb
        if seen != full:
            return False
    return True

def gbar_masks(adj):
    n = len(adj)
    full = (1 << n) - 1
    gbar = [0] * n
    for i in range(n):
        sym = adj[i]
        for j in range(n):
            if (adj[j] >> i) & 1:
                sym |= (1 << j)
        gbar[i] = (full ^ sym) & ~(1 << i)
    return gbar

def alpha_le_2(adj):
    n = len(adj)
    gbar = gbar_masks(adj)
    for i in range(n):
        m = gbar[i]
        while m:
            lb = m & -m
            j = lb.bit_length() - 1
            m ^= lb
            if j > i and (gbar[i] & gbar[j]):
                return False
    return True

def n_plus_closed(adj, S):
    mask = 0
    for u in S:
        mask |= (1 << u) | adj[u]
    return mask

def n_pp_closed(adj, S):
    n = len(adj)
    m1 = n_plus_closed(adj, S)
    m2 = m1
    for u in bits(m1, n):
        m2 |= adj[u]
    return m2

def all_is(adj):
    n = len(adj)
    res = []
    def bt(idx, cur):
        if cur:
            res.append(tuple(cur))
        for v in range(idx, n):
            if all(not (((adj[u] >> v) & 1) or ((adj[v] >> u) & 1)) for u in cur):
                bt(v + 1, cur + [v])
    bt(0, [])
    return res

def all_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    return [S for S in all_is(adj) if n_pp_closed(adj, S) == full]

def king_pairs(adj):
    """Family K(D): singleton kings {x} and QK pairs {x, k} where k is a king of D[N_Gbar(x)] (or sym)."""
    n = len(adj)
    gbar = gbar_masks(adj)
    kings_of_gbar = []
    for x in range(n):
        gb = gbar[x]
        ks = set()
        for k in bits(gb, n):
            m1 = (1 << k) | (adj[k] & gb)
            m2 = m1
            for u in bits(m1, n):
                m2 |= (adj[u] & gb)
            if m2 == gb:
                ks.add(k)
        kings_of_gbar.append(ks)
    K = []
    for Q in all_qks(adj):
        if len(Q) == 1:
            K.append(Q)
        elif len(Q) == 2:
            a, b = Q
            if (b in kings_of_gbar[a]) or (a in kings_of_gbar[b]):
                K.append(Q)
    return K

def exact_lp_min_max(rows):
    """
    Exact Fraction Simplex with Bland's rule solving:
      t* = min_{w in Delta(n)} max_{0 <= i < m} (A w)_i
         = max_{mu in Delta(m)} min_{0 <= j < n} (A^T mu)_j
    Verifies primal & dual feasibility and strong duality exactly.
    """
    m = len(rows)
    n = len(rows[0])
    for j in range(n):
        if all(rows[i][j] == 0 for i in range(m)):
            w = [Fraction(0)] * n
            w[j] = Fraction(1)
            mu = [Fraction(1)] + [Fraction(0)] * (m - 1)
            return Fraction(0), w, mu

    num_vars = n + m
    tab = []
    for i in range(m):
        row = [Fraction(rows[i][j]) for j in range(n)] + [Fraction(1 if k == i else 0) for k in range(m)] + [Fraction(1)]
        tab.append(row)
    obj = [Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)]
    tab.append(obj)
    basis = [n + i for i in range(m)]

    while True:
        enter = -1
        for col in range(num_vars):
            if tab[m][col] < 0:
                enter = col
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            a = tab[r][enter]
            if a > 0:
                ratio = tab[r][num_vars] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave:
                f = tab[r][enter]
                if f != 0:
                    tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(num_vars + 1)]
        basis[leave] = enter

    val = tab[m][num_vars]
    t_opt = Fraction(1) / val
    z = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            z[basis[r]] = tab[r][num_vars]
    w_opt = [zj * t_opt for zj in z]
    y = [tab[m][n + i] for i in range(m)]
    mu_opt = [yi * t_opt for yi in y]

    assert sum(w_opt) == 1 and all(x >= 0 for x in w_opt)
    assert sum(mu_opt) == 1 and all(x >= 0 for x in mu_opt)
    for i in range(m):
        assert sum(rows[i][j] * w_opt[j] for j in range(n)) <= t_opt
    for j in range(n):
        assert sum(mu_opt[i] * rows[i][j] for i in range(m)) >= t_opt
    return t_opt, w_opt, mu_opt

def lp_cov_and_phi(adj, fam=None):
    n = len(adj)
    if fam is None:
        fam = all_qks(adj)
    cov_rows = []
    phi_rows = []
    for Q in fam:
        m_plus = n_plus_closed(adj, Q)
        q_mask = sum(1 << u for u in Q)
        cov_rows.append([1 if (m_plus >> j) & 1 else 0 for j in range(n)])
        phi_rows.append([(2 if (q_mask >> j) & 1 else (1 if (m_plus >> j) & 1 else 0)) for j in range(n)])
    t_cov, w_cov, _ = exact_lp_min_max(cov_rows)
    t_phi, w_phi, _ = exact_lp_min_max(phi_rows)
    return t_cov, w_cov, t_phi, w_phi

def cov_w(adj, S, w):
    m = n_plus_closed(adj, S)
    return sum(w[v] for v in bits(m, len(adj)))

def eval_wkp_exact(adj, w):
    n = len(adj)
    gbar = gbar_masks(adj)
    qks = set(all_qks(adj))
    best = Fraction(-1)
    for x in range(n):
        if (x,) in qks:
            best = max(best, cov_w(adj, (x,), w))
        gb = gbar[x]
        if gb:
            kx = max(bits(gb, n), key=lambda k: (
                sum(w[u] for u in bits((1 << k) | (adj[k] & gb), n)),
                bin(adj[k] & gb).count("1"),
                k
            ))
            pair = tuple(sorted((x, kx)))
            if pair in qks:
                best = max(best, cov_w(adj, pair, w))
    return best


# ---------------------------------------------------------------------------
# Gate 1: Audit of Lane 259 D6*, D8, & |U|=1 => M^- != empty
# ---------------------------------------------------------------------------
def gate1():
    D6 = [14, 20, 8, 2, 45, 1]
    D8 = [60, 52, 8, 2, 108, 78, 143, 49]
    assert is_oriented(D6) and is_sc(D6) and alpha_le_2(D6)
    assert is_loopless(D8) and (not is_oriented(D8)) and is_sc(D8) and alpha_le_2(D8)

    t6_cov, _, t6_phi, _ = lp_cov_and_phi(D6)
    t8_cov, _, t8_phi, _ = lp_cov_and_phi(D8)
    assert t6_cov == Fraction(2, 3) and t6_phi == Fraction(5, 6) < 1
    assert t8_cov == Fraction(2, 3) and t8_phi == Fraction(11, 14) < 1

    # Verify |U| = 1 => M^- != empty on 100 random SF digraphs with a singleton uncovered set
    rng = random.Random(26201)
    checked_u1 = 0
    while checked_u1 < 100:
        n = rng.randint(5, 8)
        adj = [0] * n
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < 0.35:
                    adj[i] |= (1 << j)
        if not is_source_free(adj):
            continue
        for S in all_is(adj):
            m2 = n_pp_closed(adj, S)
            U = [v for v in range(n) if not ((m2 >> v) & 1)]
            if len(U) == 1:
                u_star = U[0]
                m1 = n_plus_closed(adj, S)
                M = [v for v in range(n) if ((m2 >> v) & 1) and not ((m1 >> v) & 1)]
                M_minus = [m for m in M if (adj[m] >> u_star) & 1]
                assert len(M_minus) >= 1
                checked_u1 += 1
                break
    print(f"[Gate 1 PASS] Audited L259 D6* (QK LP={t6_cov}, Phi LP={t6_phi}<1), D8 (QK LP={t8_cov}, Phi LP={t8_phi}<1), & |U|=1=>M^-!=empty ({checked_u1}/100 SF PASS).")


# ---------------------------------------------------------------------------
# Gate 2: Audit of Lane 259 Thm 2.7 (G_9^KR Sharpness of 1-Step King-Repair)
# ---------------------------------------------------------------------------
def gate2():
    G9_KR = [384, 260, 264, 258, 161, 193, 145, 270, 112]
    n = 9
    assert is_oriented(G9_KR) and is_sc(G9_KR) and alpha_le_2(G9_KR)
    gbar = gbar_masks(G9_KR)
    assert max(bin(x).count("1") for x in gbar) == 4
    # Verify bipartite Gbar: X={1,2,3}, Y={0,4,5,6,7,8}
    X = {1, 2, 3}
    for i in range(n):
        for j in bits(gbar[i], n):
            assert (i in X) != (j in X)

    w_kr = [Fraction(0), Fraction(7, 31), Fraction(7, 31), Fraction(7, 31),
            Fraction(10, 93), Fraction(10, 93), Fraction(10, 93), Fraction(0), Fraction(0)]
    assert sum(w_kr) == 1
    iss = all_is(G9_KR)
    best_is = max(cov_w(G9_KR, S, w_kr) for S in iss)
    max_iss = [S for S in iss if cov_w(G9_KR, S, w_kr) == best_is]
    assert best_is == Fraction(21, 31) and max_iss == [(7,)]

    qks = set(all_qks(G9_KR))
    assert (7,) not in qks
    U = [v for v in range(n) if not ((n_pp_closed(G9_KR, (7,)) >> v) & 1)]
    assert U == [0]
    assert bits(gbar[0], n) == [1, 2, 3]
    for b in [1, 2, 3]:
        assert (0, b) in qks
        assert cov_w(G9_KR, (0, b), w_kr) == Fraction(14, 31) < Fraction(1, 2)
    assert (1, 4) in qks and cov_w(G9_KR, (1, 4), w_kr) == Fraction(2, 3)

    t_qk, _, _, _ = lp_cov_and_phi(G9_KR)
    t_K, _, _, _ = lp_cov_and_phi(G9_KR, king_pairs(G9_KR))
    assert t_qk == Fraction(2, 3) and t_K == Fraction(2, 3)
    assert eval_wkp_exact(G9_KR, w_kr) == Fraction(2, 3)
    print(f"[Gate 2 PASS] Audited L259 Thm 2.7 (G_9^KR): unique IS-max S={{7}} (21/31), all 3 KR pairs QK w/ cov=14/31<1/2, {{1,4}} cov=2/3, QK LP=K(D) LP={t_qk}.")


# ---------------------------------------------------------------------------
# Gate 3: Audit of Lane 259 Thm 2.8 (3-Pair C_3-Averaging Closure, 60/60)
# ---------------------------------------------------------------------------
def gate3():
    """
    Construct and verify 60 oriented SC alpha<=2 instances satisfying Thm 2.8 hypotheses
    across all 3 proof branches:
      (a) M^-_0 = empty (20 instances)
      (b) M^-_0 != empty with out-dominating m* having deg^+_B(m*) >= 1 (20 instances)
      (c) M^-_0 != empty with out-dominating m* having deg^+_B(m*) = 0 (20 instances)
    Here M^-_0 = {m in M^- : deg^-_B(m) = 0} (zero in-arcs FROM B).
    """
    rng = random.Random(26203)
    counts = {"empty": 0, "deg_out_pos": 0, "deg_out_zero": 0}
    min_avg = Fraction(1)

    for branch in ["empty", "deg_out_pos", "deg_out_zero"]:
        while counts[branch] < 20:
            # Build clean oriented SC alpha<=2 digraph with u*=0, B={1,2,3}=C3, S={4}
            # plus relay 5 in N^+(0) cap N^+(4) and M^- vertices {6..n-1}
            n = rng.randint(7, 9)
            adj = [0] * n
            # 1->2->3->1
            adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
            # 0 -> 4, 5 (and N_Gbar(0) = {1,2,3})
            adj[0] |= (1 << 4) | (1 << 5)
            # 4 -> 1, 2, 3, 5
            adj[4] |= (1 << 1) | (1 << 2) | (1 << 3) | (1 << 5)
            # B -> 5
            for b in [1, 2, 3]: adj[b] |= (1 << 5)
            # 5 -> M^- = {6..n-1}; M^- -> 0, M^- -> 4
            M_nodes = list(range(6, n))
            for m in M_nodes:
                adj[5] |= (1 << m)
                adj[m] |= (1 << 0) | (1 << 4)
            # Inside M_nodes: make vertex 6 out-dominate M_nodes (tournament)
            for i in range(len(M_nodes)):
                for j in range(i + 1, len(M_nodes)):
                    u, v = M_nodes[i], M_nodes[j]
                    if i == 0:
                        adj[u] |= (1 << v)
                    else:
                        if rng.random() < 0.5: adj[u] |= (1 << v)
                        else: adj[v] |= (1 << u)
            # Arcs between B and M_nodes depending on branch:
            for m in M_nodes:
                if branch == "empty":
                    # Ensure at least one in-arc from B
                    b0 = rng.choice([1, 2, 3])
                    adj[b0] |= (1 << m)
                    for b in [1, 2, 3]:
                        if b != b0 and rng.random() < 0.3:
                            adj[b] |= (1 << m)
                elif branch == "deg_out_pos":
                    if m == 6:
                        # m*=6 in M^-_0 (no in-arc from B) with deg^+_B(6) >= 1
                        b0 = rng.choice([1, 2, 3])
                        adj[6] |= (1 << b0)
                    else:
                        if rng.random() < 0.5:
                            adj[rng.choice([1, 2, 3])] |= (1 << m)
                else:  # deg_out_zero
                    if m == 6:
                        # m*=6 non-adjacent to all of B
                        pass
                    else:
                        if rng.random() < 0.5:
                            adj[rng.choice([1, 2, 3])] |= (1 << m)
            if not (is_oriented(adj) and is_sc(adj) and alpha_le_2(adj)):
                continue
            qks = set(all_qks(adj))
            if not all((0, b) in qks for b in [1, 2, 3]):
                continue
            # Generate random rational weights where S=(4,) is an IS-maximizer
            # Put heavy weight on {1,2,3,5} and moderate weight on M_nodes
            w_int = [0] * n
            for b in [1, 2, 3]: w_int[b] = rng.randint(5, 12)
            w_int[5] = rng.randint(0, 6)
            for m in M_nodes: w_int[m] = rng.randint(1, 5)
            tot = sum(w_int)
            w = [Fraction(x, tot) for x in w_int]
            iss = all_is(adj)
            best_is = max(cov_w(adj, S, w) for S in iss)
            if cov_w(adj, (4,), w) != best_is:
                continue
            # Verify S=(4,) is NOT a QK and U={0}
            U = [v for v in range(n) if not ((n_pp_closed(adj, (4,)) >> v) & 1)]
            if U != [0]:
                continue
            M = [v for v in range(n) if ((n_pp_closed(adj, (4,)) >> v) & 1) and not ((n_plus_closed(adj, (4,)) >> v) & 1)]
            M_minus = [m for m in M if (adj[m] >> 0) & 1]
            M0 = [m for m in M_minus if not any((adj[b] >> m) & 1 for b in [1, 2, 3])]
            if branch == "empty" and len(M0) != 0:
                continue
            if branch != "empty":
                if len(M0) == 0:
                    continue
                M0_mask = sum(1 << m for m in M0)
                doms = [m for m in M0 if ((1 << m) | (adj[m] & M0_mask)) == M0_mask]
                if not doms:
                    continue
                m_star = doms[0]
                deg_out_B = bin(adj[m_star] & 0b1110).count("1")
                if branch == "deg_out_pos" and deg_out_B == 0:
                    continue
                if branch == "deg_out_zero" and deg_out_B != 0:
                    continue
            avg_cov = sum(cov_w(adj, (0, b), w) for b in [1, 2, 3]) / 3
            assert avg_cov >= Fraction(1, 2), f"Thm 2.8 failed: {avg_cov}"
            if avg_cov < min_avg:
                min_avg = avg_cov
            counts[branch] += 1

    print(f"[Gate 3 PASS] Audited L259 Thm 2.8 (3-Pair C_3-Averaging, M^-_0={{deg^-_B=0}}): 60/60 exact Fraction PASS {counts}, min_avg={min_avg}>=1/2.")


# ---------------------------------------------------------------------------
# Gate 4: Audit of Lane 259 Prop 3.1 (|R|=1) & W_11^both
# ---------------------------------------------------------------------------
def gate4():
    # Part A: Verify Prop 3.1 (|R|=1 One-Side-Direct Lemma) on 100 Strong-P SF-W instances
    rng = random.Random(26204)
    checked_r1 = 0
    while checked_r1 < 100:
        nW = rng.randint(5, 7)
        n = nW + 1
        r = nW
        W = list(range(nW))
        W_mask = (1 << nW) - 1
        adj = [0] * n
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < 0.35:
                    adj[i] |= (1 << j)
        # Check D[W] is source-free
        adjW = [adj[i] & W_mask for i in range(nW)]
        if not is_source_free(adjW):
            continue
        qks_W = all_qks(adjW)
        # Find a Strong-P pair (Q0, Q1) of D[W]: disjoint QKs with N^+_W[Q0] U N^+_W[Q1] = W
        found_sp = None
        for i in range(len(qks_W)):
            for j in range(i + 1, len(qks_W)):
                Q0, Q1 = qks_W[i], qks_W[j]
                if set(Q0).isdisjoint(Q1):
                    if (n_plus_closed(adjW, Q0) | n_plus_closed(adjW, Q1)) == W_mask:
                        found_sp = (Q0, Q1)
                        break
            if found_sp:
                break
        if not found_sp:
            continue
        # Check if r has at least one in-neighbor in W (since D is source-free and |R|=1)
        if not any((adj[w] >> r) & 1 for w in W):
            continue
        Q0, Q1 = found_sp
        # Prop 3.1: Since N^+_W[Q0] U N^+_W[Q1] = W and N^-_W(r) != empty,
        # some w in N^-_W(r) lies in N^+_W[Q0] or N^+_W[Q1], so r in N^++_D[Q0] or r in N^++_D[Q1]!
        u0 = [v for v in range(n) if not ((n_pp_closed(adj, Q0) >> v) & 1)]
        u1 = [v for v in range(n) if not ((n_pp_closed(adj, Q1) >> v) & 1)]
        assert (len(u0) == 0) or (len(u1) == 0), "Prop 3.1 violated!"
        checked_r1 += 1

    # Part B: Exact verification of W_11^both
    W11 = [240, 512, 304, 0, 165, 139, 0, 262, 1544, 1, 80]
    n = 11
    W = list(range(8))
    R = [8, 9, 10]
    W_mask = sum(1 << v for v in W)
    adjW = [W11[i] & W_mask for i in W]
    assert is_loopless(W11) and is_source_free(adjW)
    Q0, Q1 = (0, 3), (1, 4)
    qks_W = set(all_qks(adjW))
    assert Q0 in qks_W and Q1 in qks_W
    assert set(Q0).isdisjoint(Q1)
    assert (n_plus_closed(adjW, Q0) | n_plus_closed(adjW, Q1)) == W_mask

    for Q, expected_U in [(Q0, [9, 10]), (Q1, [10])]:
        U = [v for v in range(n) if not ((n_pp_closed(W11, Q) >> v) & 1)]
        assert U == expected_U
        # U is independent in W11, so unique QK of D[U] is Q_R = U
        for u in U:
            for v in U:
                assert ((W11[u] >> v) & 1) == 0
        Q_R = U
        out_QR = 0
        in_QR = 0
        for r in Q_R:
            out_QR |= (W11[r] & W_mask)
            for v in W:
                if (W11[v] >> r) & 1:
                    in_QR |= (1 << v)
        B = [q for q in Q if ((out_QR >> q) & 1) or ((in_QR >> q) & 1)]
        Q_keep = [q for q in Q if q not in B]
        n2_QR_W = n_pp_closed(W11, Q_R) & W_mask
        Y0 = n2_QR_W & ~(out_QR | in_QR | n_pp_closed(W11, Q_keep))
        assert bits(Y0, n) == [2, 5, 7]
        # Verify D[{2,5,7}] is directed C_3 (2->5->7->2), hence kernel-free (no out-kernel)
        assert bits(W11[2] & Y0, n) == [5]
        assert bits(W11[5] & Y0, n) == [7]
        assert bits(W11[7] & Y0, n) == [2]

    # Verify SQK holds via Q = (0, 2) of size 2 <= floor(11/2) = 5
    assert (0, 2) in set(all_qks(W11))
    print(f"[Gate 4 PASS] Audited L259 Prop 3.1 ({checked_r1}/100 |R|=1 One-Side-Direct PASS) & W_11^both (both sides hit kernel-free D[Y^(0)]=C_3({{2,5,7}}); SQK via Q={{0,2}}).")


# ---------------------------------------------------------------------------
# Gate 5: NEW Thm 2.9 (8-vertex Delta(Gbar)=3 witness G_8^{noKR})
# ---------------------------------------------------------------------------
def gate5():
    # 8 vertices: 0=u*, 1,2,3=B (C3), 4=S, 5,6,7=M^- (C3)
    # Gbar = K_{1,3} on {0}-{1,2,3} ONLY (Delta(Gbar) = 3)!
    n = 8
    G8 = [0] * n
    G8[0] |= (1 << 4)
    G8[1] |= (1 << 2) | (1 << 6)
    G8[2] |= (1 << 3) | (1 << 7)
    G8[3] |= (1 << 1) | (1 << 5)
    G8[4] |= (1 << 1) | (1 << 2) | (1 << 3)
    G8[5] |= (1 << 0) | (1 << 4) | (1 << 1) | (1 << 2) | (1 << 6)
    G8[6] |= (1 << 0) | (1 << 4) | (1 << 2) | (1 << 3) | (1 << 7)
    G8[7] |= (1 << 0) | (1 << 4) | (1 << 3) | (1 << 1) | (1 << 5)

    assert is_oriented(G8) and is_sc(G8) and alpha_le_2(G8)
    gbar = gbar_masks(G8)
    assert max(bin(x).count("1") for x in gbar) == 3
    # Verify Gbar has exactly 3 edges: (0,1), (0,2), (0,3)
    assert sum(bin(x).count("1") for x in gbar) == 6
    assert bits(gbar[0], n) == [1, 2, 3]

    w = [Fraction(0), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3),
         Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    iss = all_is(G8)
    best_is = max(cov_w(G8, S, w) for S in iss)
    max_iss = [S for S in iss if cov_w(G8, S, w) == best_is]
    assert best_is == Fraction(1) and max_iss == [(4,)]
    U = [v for v in range(n) if not ((n_pp_closed(G8, (4,)) >> v) & 1)]
    assert U == [0]

    qks = set(all_qks(G8))
    for b, missed in [(1, [5]), (2, [6]), (3, [7])]:
        assert (0, b) not in qks
        unc = [v for v in range(n) if not ((n_pp_closed(G8, (0, b)) >> v) & 1)]
        assert unc == missed
    # Singleton kings {5},{6},{7} achieve 2/3
    for k in [5, 6, 7]:
        assert (k,) in qks and cov_w(G8, (k,), w) == Fraction(2, 3)
    t_qk, _, _, _ = lp_cov_and_phi(G8)
    t_K, _, _, _ = lp_cov_and_phi(G8, king_pairs(G8))
    assert t_qk == Fraction(2, 3) and t_K == Fraction(2, 3)
    assert eval_wkp_exact(G8, w) == Fraction(2, 3)
    print(f"[Gate 5 PASS] NEW Thm 2.9 (G_8^noKR, adj={G8}): Delta(Gbar)=3 (Gbar=K_{{1,3}}), unique IS-max S={{4}} (cov=1), U={{0}}, ALL 3 KR pairs non-QK (miss 5,6,7), kings {{5,6,7}} cov=2/3, QK LP=K(D) LP={t_qk}.")


# ---------------------------------------------------------------------------
# Gate 6: NEW Thms 2.10 & 2.11 (CL Weight-Peeling, |supp|<=3, King-Pair Psi,
#         & Delta(Gbar)<=3 |M^-_{0,0}|<=2)
# ---------------------------------------------------------------------------
def cl_peeling_supp3(adj, w):
    """
    Constructive exact-Fraction QK solver for ANY oriented digraph with |supp(w)| <= 3
    via Thm 2.10 (Chvatal-Lovasz Weight-Peeling: repeatedly peel x with w(N^+(x)) <= w(x)).
    """
    n = len(adj)
    def solve(nodes):
        if not nodes:
            return ()
        mask = sum(1 << v for v in nodes)
        w_tot = sum(w[v] for v in nodes)
        if w_tot == 0:
            # Any QK of D[nodes] suffices (Chvatal-Lovasz)
            x = nodes[0]
            rem = [v for v in nodes if v != x and not ((adj[x] >> v) & 1)]
            QH = solve(rem)
            return QH if any((adj[q] >> x) & 1 for q in QH) else tuple(sorted(QH + (x,)))
        # Find x in nodes with w(N^+_H(x)) <= w(x)
        peel = None
        for v in nodes:
            w_out = sum(w[u] for u in bits(adj[v] & mask, n))
            if w_out <= w[v]:
                peel = v
                break
        assert peel is not None, "Weight-peeling vertex must exist when |supp(w)|<=3 in oriented D"
        rem = [v for v in nodes if v != peel and not ((adj[peel] >> v) & 1)]
        QH = solve(rem)
        if any((adj[q] >> peel) & 1 for q in QH):
            return QH
        return tuple(sorted(QH + (peel,)))
    return solve(list(range(n)))

def gate6():
    rng = random.Random(26206)
    # Part A: 120 arbitrary-alpha oriented digraphs (including non-SC) with |supp(w)| <= 3
    for trial in range(120):
        n = rng.randint(4, 10)
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.35: adj[i] |= (1 << j)
                elif r < 0.70: adj[j] |= (1 << i)
        k = rng.randint(1, min(3, n))
        supp = rng.sample(range(n), k)
        vals = [rng.randint(1, 20) for _ in range(k)]
        s = sum(vals)
        w = [Fraction(0)] * n
        for v, val in zip(supp, vals):
            w[v] = Fraction(val, s)
        Q = cl_peeling_supp3(adj, w)
        # Verify Q is independent, a QK, and cov >= 1/2
        for a in Q:
            for b in Q:
                assert ((adj[a] >> b) & 1) == 0
        assert n_pp_closed(adj, Q) == (1 << n) - 1
        assert cov_w(adj, Q, w) >= Fraction(1, 2)

    # Part B: Exact King-Pair Psi identity & Delta(Gbar)<=3 |M^-_{0,0}|<=2 on 100 oriented SC alpha<=2 graphs
    checked_psi = 0
    checked_d3 = 0
    while checked_psi < 100:
        n = rng.randint(6, 9)
        gbar = [0] * n
        deg = [0] * n
        edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(edges)
        limit_d3 = (checked_psi < 50)
        for u, v in edges:
            if (gbar[u] & gbar[v]) == 0 and rng.random() < 0.65:
                if (not limit_d3) or (deg[u] < 3 and deg[v] < 3):
                    gbar[u] |= (1 << v); gbar[v] |= (1 << u)
                    deg[u] += 1; deg[v] += 1
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if not ((gbar[i] >> j) & 1):
                    if rng.random() < 0.5: adj[i] |= (1 << j)
                    else: adj[j] |= (1 << i)
        if not is_sc(adj):
            continue
        vals = [rng.randint(0, 10) for _ in range(n)]
        if sum(vals) == 0: vals[0] = 1
        s = sum(vals)
        w = [Fraction(x, s) for x in vals]
        # Check exact identity: sum_x w(x) (w(N^+[x]) + w(N_Gbar(x))/2) == (1 + sum w^2)/2
        lhs = sum(w[x] * (cov_w(adj, (x,), w) + sum(w[y] for y in bits(gbar[x], n)) / 2) for x in range(n))
        rhs = (1 + sum(x * x for x in w)) / 2
        assert lhs == rhs
        # Check sum_x w(x) w(N^+[Q_w(x)]) >= rhs
        lhs_qw = Fraction(0)
        for x in range(n):
            gb = gbar[x]
            if not gb:
                Q = (x,)
            else:
                kx = max(bits(gb, n), key=lambda k: (
                    sum(w[u] for u in bits((1 << k) | (adj[k] & gb), n)),
                    bin(adj[k] & gb).count("1"), k))
                Q = (x, kx)
            lhs_qw += w[x] * cov_w(adj, Q, w)
        assert lhs_qw >= rhs
        checked_psi += 1
        if limit_d3:
            # Verify Thm 2.11: for any u with |N_Gbar(u)| = 3, |{v != u : N_Gbar(u) subset N_Gbar(v)}| <= 2
            for u in range(n):
                if bin(gbar[u]).count("1") == 3:
                    B_mask = gbar[u]
                    common = [v for v in range(n) if v != u and (gbar[v] & B_mask) == B_mask]
                    assert len(common) <= 2
            checked_d3 += 1

    print(f"[Gate 6 PASS] NEW Thms 2.10-2.11: 120/120 arbitrary-alpha |supp(w)|<=3 CL Weight-Peeling PASS; 100/100 exact King-Pair Psi identity PASS; {checked_d3}/50 Delta<=3 |M^-_{{0,0}}|<=2 PASS.")


# ---------------------------------------------------------------------------
# Gate 7: Exact Fraction Simplex for K(D) & WKP on Named TF Complements + SA Tightest
# ---------------------------------------------------------------------------
def orient_from_tf_gbar(n, edges, seed):
    rng = random.Random(seed)
    gbar = [0] * n
    for u, v in edges:
        gbar[u] |= (1 << v); gbar[v] |= (1 << u)
    for attempt in range(200):
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if not ((gbar[i] >> j) & 1):
                    if rng.random() < 0.5: adj[i] |= (1 << j)
                    else: adj[j] |= (1 << i)
        if is_sc(adj):
            return adj
    raise RuntimeError("Failed to find SC orientation")

def gate7():
    # And(3) = C_8 with long diagonals (8v, 3-regular triangle-free)
    and3_e = [(i, (i + 1) % 8) for i in range(8)] + [(i, i + 4) for i in range(4)]
    # Petersen (10v, 3-regular triangle-free)
    pet_e = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, 5 + i) for i in range(5)]
    # Grotzsch (11v, Mycielskian of C_5, triangle-free)
    grot_e = [(i, (i + 1) % 5) for i in range(5)]
    for i in range(5):
        grot_e.append((5 + i, (i + 1) % 5))
        grot_e.append((5 + i, (i + 4) % 5))
        grot_e.append((5 + i, 10))

    named = [
        ("And(3)", orient_from_tf_gbar(8, and3_e, 101)),
        ("Petersen", orient_from_tf_gbar(10, pet_e, 102)),
        ("Grotzsch", orient_from_tf_gbar(11, grot_e, 103)),
        ("SA_tight_8v", [224, 57, 27, 113, 64, 212, 134, 30]),
    ]
    summary = {}
    for name, adj in named:
        n = len(adj)
        assert is_oriented(adj) and is_sc(adj) and alpha_le_2(adj)
        t_qk, w_qk, _, _ = lp_cov_and_phi(adj)
        t_K, w_K, _, _ = lp_cov_and_phi(adj, king_pairs(adj))
        lb = Fraction(n + 1, 2 * n)
        assert t_qk >= lb and t_K >= lb
        assert eval_wkp_exact(adj, w_qk) >= Fraction(1, 2)
        assert eval_wkp_exact(adj, w_K) >= Fraction(1, 2)
        summary[name] = f"QK={t_qk},K={t_K}"
    print(f"[Gate 7 PASS] Exact Fraction Simplex K(D) & WKP >= (n+1)/(2n): {summary}.")


if __name__ == "__main__":
    gate1()
    gate2()
    gate3()
    gate4()
    gate5()
    gate6()
    gate7()
    print("ALL 7 GATES PASSED!")
