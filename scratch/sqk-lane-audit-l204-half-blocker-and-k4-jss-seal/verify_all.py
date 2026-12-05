#!/usr/bin/env python3
"""
SQK Lane 206 — Complete Exact Integer / Fraction Verification Suite
Audits Lane 204 (Lemma 2.0, Thms 2.1, 3.1, 3.2), verifies Target 2
(D15_3blocked, D16_3blocked, Upgraded Thm 2.1'), and verifies Target 3
(New Thm 3.1+ Relaxed-2-Reach Half-Blocker Lift & New Thm 3.3 Half-Blocker Serial-Star Lift).
"""
from fractions import Fraction
import random
import sys

# ============================================================================
# Core exact digraph & QK utilities
# ============================================================================
def is_indep(out, S):
    m = S
    while m:
        u = (m & -m).bit_length() - 1
        if out[u] & S:
            return False
        m ^= (1 << u)
    return True

def n_plus_closed(out, S):
    c = S
    m = S
    while m:
        u = (m & -m).bit_length() - 1
        c |= out[u]
        m ^= (1 << u)
    return c

def is_qk(n, out, S):
    if not is_indep(out, S):
        return False
    c1 = n_plus_closed(out, S)
    c2 = n_plus_closed(out, c1)
    return c2 == (1 << n) - 1

def in_masks(n, out):
    inm = [0] * n
    for u in range(n):
        m = out[u]
        while m:
            v = (m & -m).bit_length() - 1
            inm[v] |= (1 << u)
            m ^= (1 << v)
    return inm

def is_source_free(n, out):
    inm = in_masks(n, out)
    return all(inm[v] != 0 for v in range(n))

def is_sc(n, out):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            m = out[u] & ~vis
            while m:
                v = (m & -m).bit_length() - 1
                vis |= (1 << v)
                q.append(v)
                m ^= (1 << v)
        if vis != full:
            return False
    return True

def all_qks(n, out):
    inm = in_masks(n, out)
    res = []
    def bt(i, cur, forb):
        if i == n:
            if is_qk(n, out, cur):
                res.append(cur)
            return
        bt(i + 1, cur, forb)
        if not ((forb >> i) & 1):
            bt(i + 1, cur | (1 << i), forb | out[i] | inm[i])
    bt(0, 0, 0)
    return res

def qk_stats(n, out, K_mask=0b1111):
    qks = all_qks(n, out)
    disj = sum(1 for q in qks if (q & K_mask) == 0)
    full = (1 << n) - 1
    covs = [n_plus_closed(out, q) for q in qks]
    sp = 0
    for i in range(len(qks)):
        qi, ci = qks[i], covs[i]
        for j in range(i + 1, len(qks)):
            if (qi & qks[j]) == 0 and (ci | covs[j]) == full:
                sp += 1
    return len(qks), disj, sp, qks

def verify_jss_dist(n, out, dist, require_qk=True):
    if sum(dist.values()) != Fraction(1):
        return False, None, None
    inc = [Fraction(0)] * n
    cov = [Fraction(0)] * n
    for S, w in dist.items():
        if w < 0:
            return False, None, None
        if w == 0:
            continue
        if require_qk:
            if not is_qk(n, out, S):
                return False, None, None
        else:
            if not is_indep(out, S):
                return False, None, None
        c = n_plus_closed(out, S)
        for v in range(n):
            if (S >> v) & 1: inc[v] += w
            if (c >> v) & 1: cov[v] += w
    ok = all(inc[v] <= Fraction(1, 2) and cov[v] >= Fraction(1, 2) for v in range(n))
    return ok, max(inc) if n else Fraction(0), min(cov) if n else Fraction(1)

def solve_jss_exact(n, out):
    qks = all_qks(n, out)
    if not qks:
        return None
    full = (1 << n) - 1
    covs = [n_plus_closed(out, q) for q in qks]
    # Fast path 1: Strong P pair
    for i in range(len(qks)):
        qi, ci = qks[i], covs[i]
        for j in range(i + 1, len(qks)):
            if (qi & qks[j]) == 0 and (ci | covs[j]) == full:
                return {qi: Fraction(1, 2), qks[j]: Fraction(1, 2)}
    # Fast path 2: uniform over all QKs
    m = len(qks)
    inc = [0] * n
    cov = [0] * n
    for q, c in zip(qks, covs):
        for v in range(n):
            if (q >> v) & 1: inc[v] += 1
            if (c >> v) & 1: cov[v] += 1
    if all(2 * inc[v] <= m and 2 * cov[v] >= m for v in range(n)):
        return {q: Fraction(1, m) for q in qks}
    # LP + exact Fraction verification
    import numpy as np
    from scipy.optimize import linprog
    A_ub = np.zeros((2 * n, m), dtype=float)
    b_ub = np.zeros(2 * n, dtype=float)
    for v in range(n):
        for i, (q, c) in enumerate(zip(qks, covs)):
            if (q >> v) & 1: A_ub[v, i] = 1.0
            if (c >> v) & 1: A_ub[n + v, i] = -1.0
        b_ub[v] = 0.5
        b_ub[n + v] = -0.5
    A_ub_t = np.hstack([A_ub, np.ones((2 * n, 1))])
    A_eq_t = np.hstack([np.ones((1, m)), np.zeros((1, 1))])
    c_obj = np.zeros(m + 1)
    c_obj[-1] = -1.0
    bounds = [(0, None)] * m + [(None, None)]
    res = linprog(c_obj, A_ub=A_ub_t, b_ub=b_ub, A_eq=A_eq_t, b_eq=np.array([1.0]), bounds=bounds, method="highs")
    if not res.success or res.x[-1] < -1e-9:
        return None
    p_flt = res.x[:m]
    for lim in (100, 1000, 10000, 1000000):
        dist = {}
        for i, val in enumerate(p_flt):
            if val > 1e-10:
                dist[qks[i]] = Fraction(val).limit_denominator(lim)
        tot = sum(dist.values())
        if tot == 0:
            continue
        dist = {q: w / tot for q, w in dist.items()}
        ok, _, _ = verify_jss_dist(n, out, dist, require_qk=True)
        if ok:
            return dist
    return None

def lemma_2_0_relaxed_jss(n, out):
    """Constructive Lemma 2.0 (Universal Source-Peeling Relaxed-JSS) in exact Fraction arithmetic."""
    if n == 0:
        return {0: Fraction(1)}
    inm = in_masks(n, out)
    sources = [v for v in range(n) if inm[v] == 0]
    if not sources:
        dist = solve_jss_exact(n, out)
        assert dist is not None, f"No JSS on SF digraph n={n}"
        return dist
    s = sources[0]
    rem1 = [v for v in range(n) if v != s and not ((out[s] >> v) & 1)]
    rem2 = [v for v in range(n) if v != s]
    def sub_dist(rem):
        k = len(rem)
        idx_map = {v: i for i, v in enumerate(rem)}
        sub_out = [0] * k
        for i, u in enumerate(rem):
            m = out[u]
            while m:
                v = (m & -m).bit_length() - 1
                if v in idx_map:
                    sub_out[i] |= (1 << idx_map[v])
                m ^= (1 << v)
        d = lemma_2_0_relaxed_jss(k, sub_out)
        lifted = {}
        for S, w in d.items():
            orig = 0
            for i in range(k):
                if (S >> i) & 1:
                    orig |= (1 << rem[i])
            lifted[orig] = lifted.get(orig, Fraction(0)) + w
        return lifted
    d1 = sub_dist(rem1)
    d2 = sub_dist(rem2)
    res = {}
    for S, w in d1.items():
        kS = S | (1 << s)
        res[kS] = res.get(kS, Fraction(0)) + w * Fraction(1, 2)
    for S, w in d2.items():
        res[S] = res.get(S, Fraction(0)) + w * Fraction(1, 2)
    return res

def induced_subdigraph(n, out, verts):
    k = len(verts)
    idx = {v: i for i, v in enumerate(verts)}
    sub = [0] * k
    for i, u in enumerate(verts):
        m = out[u]
        while m:
            v = (m & -m).bit_length() - 1
            if v in idx:
                sub[i] |= (1 << idx[v])
            m ^= (1 << v)
    return k, sub

# ============================================================================
# Upgraded Theorem 2.1' (Quarter-Kernel + 3-Leaf Residual Half-Blocker Closure)
# ============================================================================
def apply_upgraded_thm_2_1(n, out, K_mask, P1_verts, bases):
    """
    Verifies all hypotheses of Repaired & Upgraded Theorem 2.1':
      - K_mask is an out-kernel of size 4, P1_verts subseteq N^+(k1)
      - bases = [B2, B3, B4] are independent, each hits one of k2,k3,k4 and avoids k1
      - EVERY B_j 2-reaches ALL of V(D) (including all of P1!)
      - For every p in P1, effective coverage sum_{j=2}^4 c_j(p) >= 1
        (where c_j(p)=1 if p in N^+[B_j], 1/2 if p in F_j or p has a residual half-blocker x in F_j
         with N^-_{F_j}[x] subseteq N^-_D(p), else 0).
    Constructs exact Fraction mixture mu = 1/4*delta_K + 1/4*(mu2 + mu3 + mu4) and verifies full JSS(D)!
    """
    assert is_qk(n, out, K_mask) and n_plus_closed(out, K_mask) == (1 << n) - 1
    inm = in_masks(n, out)
    full = (1 << n) - 1
    P1_mask = 0
    for p in P1_verts:
        P1_mask |= (1 << p)
    # Check every B_j is a valid QK of D (equivalently independent and 2-reaches ALL of V(D), incl. P1!)
    F_list = []
    for B in bases:
        assert is_indep(out, B)
        c1 = n_plus_closed(out, B)
        c2 = n_plus_closed(out, c1)
        assert c2 == full, "Repaired Thm 2.1' requires every B_j to 2-reach all of V(D) (incl. P1)!"
        # F_j = P1 \ N_D[B]
        nb = c1
        m = B
        while m:
            u = (m & -m).bit_length() - 1
            nb |= inm[u]
            m ^= (1 << u)
        Fj = [p for p in P1_verts if not ((nb >> p) & 1)]
        F_list.append((B, c1, Fj))
    # Check effective coverage credit on P1
    for p in P1_verts:
        credit = Fraction(0)
        for B, c1, Fj in F_list:
            if (c1 >> p) & 1:
                credit += Fraction(1)
            elif p in Fj:
                credit += Fraction(1, 2)
            else:
                # Check residual half-blocker x in Fj with N^-_{Fj}[x] subseteq N^-_D(p)
                Fj_mask = 0
                for x in Fj:
                    Fj_mask |= (1 << x)
                has_hb = False
                for x in Fj:
                    nm_x_Fj = (inm[x] & Fj_mask) | (1 << x)
                    if (nm_x_Fj & ~inm[p]) == 0:
                        has_hb = True
                        break
                if has_hb:
                    credit += Fraction(1, 2)
        assert credit >= Fraction(1), f"Vertex {p} has effective credit {credit} < 1"
    # Construct exact Fraction mixture mu = 1/4*delta_K + 1/4*sum mu_j
    mu = {K_mask: Fraction(1, 4)}
    for B, _, Fj in F_list:
        kF, subF = induced_subdigraph(n, out, Fj)
        nuF = lemma_2_0_relaxed_jss(kF, subF)
        for S, w in nuF.items():
            orig = B
            for i in range(kF):
                if (S >> i) & 1:
                    orig |= (1 << Fj[i])
            mu[orig] = mu.get(orig, Fraction(0)) + w * Fraction(1, 4)
    ok, max_inc, min_cov = verify_jss_dist(n, out, mu, require_qk=True)
    assert ok, f"Constructed mixture failed JSS(D)! max_inc={max_inc}, min_cov={min_cov}"
    return mu, max_inc, min_cov

# ============================================================================
# Named |K|=4 witnesses
# ============================================================================
def build_D14():
    n = 14
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    k1, k2, k3, k4 = 0, 1, 2, 3
    a12, a13, a14 = 4, 5, 6
    add(a12, k1); add(a12, k2); add(k2, a12)
    add(a13, k1); add(a13, k3); add(k3, a13)
    add(a14, k1); add(a14, k4); add(k4, a14)
    add(a12, a13); add(a13, a14); add(a14, a12)
    for p in range(7, 14):
        add(k1, p)
    for i in range(7):
        for d in (1, 2, 4):
            add(7 + i, 7 + (i + d) % 7)
    return n, out

def build_D14_adv():
    """Strongly connected D14 with adversarial P7 <-> C3 arcs (still 0 SP, 0 disj K)."""
    n, out = build_D14()
    # Add P7 <-> C3 arcs (so SC!) while preventing {7,a13}, {8,a14}, {9,a12} from being QKs:
    out[7] |= (1 << 4); out[5] |= (1 << 7) # 7->a12, a13->7
    out[8] |= (1 << 5); out[6] |= (1 << 8) # 8->a13, a14->8
    out[9] |= (1 << 6); out[4] |= (1 << 9) # 9->a14, a12->9
    return n, out

def build_D15_3blocked():
    """Exact 15-vertex |K|=4 Strong P counterexample with a 3-blocked-0-covered vertex 14 in P1."""
    n, out = build_D14()
    out.append(0)
    n = 15
    out[0] |= (1 << 14) # k1 -> 14
    for i in range(7, 14):
        out[i] |= (1 << 14) # P7 -> 14
    out[14] |= (1 << 4) | (1 << 5) | (1 << 6) # 14 -> a12, a13, a14 (3-blocked, 0-covered!)
    return n, out

def build_D16_3blocked():
    """Exact 16-vertex |K|=4 Strong P counterexample where 15 is 3-blocked-0-covered and has unique in-neighbor 14 (source of P1)."""
    n, out = build_D14()
    out.extend([0, 0])
    n = 16
    out[0] |= (1 << 14) | (1 << 15) # k1 -> 14, 15
    out[14] |= (1 << 15) # 14 -> 15 (only in-neighbor of 15 in P1!)
    for i in range(7, 14):
        out[15] |= (1 << i) # 15 -> P7 (so F* = empty, {15} still misses source 14!)
    out[15] |= (1 << 4) | (1 << 5) | (1 << 6) # 15 -> a12, a13, a14 (3-blocked, 0-covered!)
    return n, out

def build_W9_GapA():
    """Exact 9-vertex refutation of Lane 204 Thm 2.1 under weak 'at least one B_j hits A_1' (Gap A: source in F2)."""
    n = 9
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    add(4, 0)
    add(4, 1); add(1, 5)
    add(5, 2); add(2, 6)
    add(6, 3); add(3, 4)
    add(4, 5); add(5, 6); add(6, 4)
    add(0, 7); add(0, 8)
    add(7, 8) # 7 is a source of P1
    return n, out

def build_W10_GapB():
    """Exact 10-vertex refutation of Lane 204 Thm 2.1 under weak 'at least one B_j hits A_1' (Gap B: 1-blocked P1 vertex unextendable)."""
    n = 10
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    add(4, 0)
    add(4, 1); add(1, 5)
    add(5, 2); add(2, 6)
    add(6, 3); add(3, 4)
    add(4, 5); add(5, 6); add(6, 4)
    for p in (7, 8, 9):
        add(0, p)
    add(7, 8); add(8, 9); add(9, 8)
    add(7, 6) # 7 -> a4 (blocked ONLY by B2={k2, a4}, 0 vertices 2-blocked-0-covered!)
    return n, out

# ============================================================================
# Lifts for Thm 3.1, Thm 3.1+, Thm 3.2, Thm 3.3
# ============================================================================
def lift_half_blocker(nH, outH, muH, K_specs, relaxed_2reach=False):
    """
    Verifies Thm 3.1 (relaxed_2reach=False) or New Thm 3.1+ (relaxed_2reach=True).
    K_specs: list of (Ak, Bk, ck_or_None) where ck_or_None=None allowed iff |Bk| <= 1.
    """
    mK = len(K_specs)
    nD = nH + mK
    outD = outH[:] + [0] * mK
    inH = in_masks(nH, outH)
    for idx, (Ak, Bk, ck) in enumerate(K_specs):
        k = nH + idx
        assert Ak != 0 and (Ak & Bk) == 0
        n_minus_Ak = 0
        m = Ak
        while m:
            a = (m & -m).bit_length() - 1
            n_minus_Ak |= inH[a]
            m ^= (1 << a)
        # Check 2-reach condition on B_k
        mb = Bk
        while mb:
            b = (mb & -mb).bit_length() - 1
            if not ((n_minus_Ak >> b) & 1):
                assert relaxed_2reach, "Thm 3.1 requires B_k subseteq N^-_H(A_k)"
                adj_b = outH[b] | inH[b] | (1 << b)
                ok_b = False
                ma = Ak
                while ma:
                    a = (ma & -ma).bit_length() - 1
                    nm_a = inH[a] | (1 << a)
                    nmm_a = 0
                    my = inH[a]
                    while my:
                        y = (my & -my).bit_length() - 1
                        nmm_a |= inH[y]
                        my ^= (1 << y)
                    if not ((nmm_a >> b) & 1) and ((nmm_a & ~nm_a) & ~adj_b) == 0:
                        ok_b = True
                        break
                    ma ^= (1 << a)
                assert ok_b, f"Vertex b={b} fails relaxed 2-reach condition!"
            mb ^= (1 << b)
        # Check half-blocker condition
        if Bk.bit_count() >= 2:
            assert ck is not None
            Uk = (inH[ck] | (1 << ck)) & ~Ak
            assert (Uk & Bk) == 0
            mu_iter = Uk
            while mu_iter:
                u = (mu_iter & -mu_iter).bit_length() - 1
                mb = Bk
                while mb:
                    b = (mb & -mb).bit_length() - 1
                    assert ((outH[u] >> b) & 1) or ((outH[b] >> u) & 1)
                    mb ^= (1 << b)
                mu_iter ^= (1 << u)
        # Add arcs
        m = Ak
        while m:
            a = (m & -m).bit_length() - 1
            outD[a] |= (1 << k)
            m ^= (1 << a)
        outD[k] |= Bk
    # Lift distribution
    cur_dist = dict(muH)
    for idx, (Ak, Bk, ck) in enumerate(K_specs):
        k = nH + idx
        n_minus_Ak = 0
        m = Ak
        while m:
            a = (m & -m).bit_length() - 1
            n_minus_Ak |= inH[a]
            m ^= (1 << a)
        pk = betak = rk = qk = Fraction(0)
        for Q, w in muH.items():
            if Q & Ak:
                pk += w
            elif Q & Bk:
                betak += w
            elif (Q & n_minus_Ak) == 0:
                rk += w
            else:
                qk += w
        assert pk + betak + rk + qk == Fraction(1)
        assert rk <= Fraction(1, 2) and betak <= Fraction(1, 2)
        theta = Fraction(0) if qk == 0 else min(Fraction(1), (Fraction(1, 2) - rk) / qk)
        assert Fraction(0) <= theta <= Fraction(1)
        new_dist = {}
        for Q, w in cur_dist.items():
            QH = Q & ((1 << nH) - 1)
            if (QH & Ak) or (QH & Bk):
                new_dist[Q] = new_dist.get(Q, Fraction(0)) + w
            elif (QH & n_minus_Ak) == 0:
                Qk = Q | (1 << k)
                new_dist[Qk] = new_dist.get(Qk, Fraction(0)) + w
            else:
                if theta > 0:
                    Qk = Q | (1 << k)
                    new_dist[Qk] = new_dist.get(Qk, Fraction(0)) + w * theta
                if theta < 1:
                    new_dist[Q] = new_dist.get(Q, Fraction(0)) + w * (1 - theta)
        cur_dist = new_dist
    ok, _, _ = verify_jss_dist(nD, outD, cur_dist, require_qk=True)
    assert ok, "Half-Blocker lift failed exact JSS(D)!"
    return nD, outD, cur_dist

def lift_hb_serial_star(nH, outH, muH, star_specs):
    """
    Verifies Thm 3.2 (|A_k|=1, B_S=0) and New Thm 3.3 (general A_k with half-blocker c, general B_S with d in A_k).
    star_specs: list of (Ak, digon_mask_in_Ak, list_of_s_out_masks, c_opt, d_in_Ak)
    """
    inH = in_masks(nH, outH)
    nD = nH
    outD = outH[:]
    nodes = []
    for Ak, dig_mask, s_outs, c_opt, d_in_Ak in star_specs:
        assert Ak != 0 and (dig_mask & ~Ak) == 0 and ((Ak >> d_in_Ak) & 1)
        # Cond 1
        if Ak.bit_count() >= 2:
            assert c_opt is not None
            nm_c = inH[c_opt] | (1 << c_opt)
            assert (nm_c & Ak) == 0
            ma = Ak
            while ma:
                a = (ma & -ma).bit_length() - 1
                assert (nm_c & ~(outH[a] | inH[a])) == 0
                ma ^= (1 << a)
        # Cond 2
        BS = 0
        for so in s_outs:
            BS |= (so & ~Ak)
        W = (inH[d_in_Ak] | (1 << d_in_Ak)) & ~Ak
        assert (W & BS) == 0
        mb = BS
        while mb:
            b = (mb & -mb).bit_length() - 1
            assert (W & ~(outH[b] | inH[b])) == 0
            mb ^= (1 << b)
        # Build star in D
        k = nD
        nD += 1
        outD.append(dig_mask)
        ma = Ak
        while ma:
            a = (ma & -ma).bit_length() - 1
            outD[a] |= (1 << k)
            ma ^= (1 << a)
        s_mask = 0
        for so in s_outs:
            s = nD
            nD += 1
            outD.append(so)
            outD[k] |= (1 << s)
            s_mask |= (1 << s)
        nodes.append((Ak, BS, k, s_mask))
    # Lift distribution
    cur_dist = dict(muH)
    for Ak, BS, k, s_mask in nodes:
        n_minus_Ak = 0
        ma = Ak
        while ma:
            a = (ma & -ma).bit_length() - 1
            n_minus_Ak |= inH[a]
            ma ^= (1 << a)
        pk = r_plus_g = delta = Fraction(0)
        for Q, w in muH.items():
            if Q & Ak:
                pk += w
            elif (Q & n_minus_Ak) == 0 or (Q & BS) != 0:
                r_plus_g += w
            else:
                delta += w
        assert pk + r_plus_g + delta == Fraction(1)
        assert pk <= Fraction(1, 2) and r_plus_g <= Fraction(1, 2)
        theta = Fraction(0) if delta == 0 else (Fraction(1, 2) - r_plus_g) / delta
        assert Fraction(0) <= theta <= Fraction(1)
        new_dist = {}
        for Q, w in cur_dist.items():
            QH = Q & ((1 << nH) - 1)
            if QH & Ak:
                new_dist[Q] = new_dist.get(Q, Fraction(0)) + w
            elif (QH & n_minus_Ak) == 0 or (QH & BS) != 0:
                Qk = Q | (1 << k)
                new_dist[Qk] = new_dist.get(Qk, Fraction(0)) + w
            else:
                if theta > 0:
                    Qk = Q | (1 << k)
                    new_dist[Qk] = new_dist.get(Qk, Fraction(0)) + w * theta
                if theta < 1:
                    Qs = Q | s_mask
                    new_dist[Qs] = new_dist.get(Qs, Fraction(0)) + w * (1 - theta)
        cur_dist = new_dist
    ok, _, _ = verify_jss_dist(nD, outD, cur_dist, require_qk=True)
    assert ok, "Half-Blocker Serial-Star lift failed exact JSS(D)!"
    return nD, outD, cur_dist

# ============================================================================
# RUN ALL 4 SUITES
# ============================================================================
def main():
    print("=== SUITE 1: Independent Audit of Lane 204 ===")
    # 1.1 Lemma 2.0
    rng = random.Random(20601)
    adv_F = [
        (1, [0]), (2, [0, 0]), (3, [0b10, 0b100, 0]),
        (4, [0b10, 0b100, 0b1000, 0]), (4, [0b1110, 0, 0, 0]),
        (5, [0b10, 0b100, 0b1000, 0b10000, 0b1000]),
        (6, [0b10, 0, 0b1000, 0b10000, 0b100, 0]),
    ]
    l20_non_qk = 0
    for nF, outF in adv_F:
        d = lemma_2_0_relaxed_jss(nF, outF)
        ok, _, _ = verify_jss_dist(nF, outF, d, require_qk=False)
        assert ok
        if not verify_jss_dist(nF, outF, d, require_qk=True)[0]:
            l20_non_qk += 1
    for _ in range(113):
        nF = rng.randint(1, 7)
        p = rng.choice([0.0, 0.15, 0.3, 0.5, 0.7])
        outF = [0] * nF
        for u in range(nF):
            for v in range(nF):
                if u != v and rng.random() < p:
                    outF[u] |= (1 << v)
        d = lemma_2_0_relaxed_jss(nF, outF)
        assert verify_jss_dist(nF, outF, d, require_qk=False)[0]
        if not verify_jss_dist(nF, outF, d, require_qk=True)[0]:
            l20_non_qk += 1
    print(f"  [PASS] 1.1 Lemma 2.0: 120/120 exact Fraction Relaxed-JSS pass ({l20_non_qk}/120 have non-QK support sets due to sources).")

    # 1.2 Theorem 2.1 Audit: Gap A & Gap B refutations + Repaired Thm 2.1' on D14 & D14_adv
    nA, outA = build_W9_GapA()
    assert is_source_free(nA, outA)
    B2A, B3A, B4A = (1<<1)|(1<<6), (1<<2)|(1<<4), (1<<3)|(1<<5)
    for B in (B2A, B3A, B4A):
        assert is_indep(outA, B)
        assert (n_plus_closed(outA, n_plus_closed(outA, B)) & 0x7f) == 0x7f
    # Lemma 2.0 on F2 = {7->8} produces {8} and {}, neither extending B2A to a QK of W9_GapA!
    assert is_qk(nA, outA, B2A | (1<<7)) and not is_qk(nA, outA, B2A | (1<<8)) and not is_qk(nA, outA, B2A)

    nB, outB = build_W10_GapB()
    assert is_source_free(nB, outB)
    B2B, B3B, B4B = (1<<1)|(1<<6), (1<<2)|(1<<4), (1<<3)|(1<<5)
    assert not any(is_qk(nB, outB, B2B | (((s&1)<<8) | (((s>>1)&1)<<9))) for s in range(4))

    n14, out14 = build_D14()
    nq14, nd14, nsp14, _ = qk_stats(n14, out14)
    assert (nq14, nd14, nsp14) == (56, 0, 0)
    bases_K13 = [(1<<1)|(1<<5), (1<<2)|(1<<6), (1<<3)|(1<<4)]
    _, mi14, mc14 = apply_upgraded_thm_2_1(n14, out14, 0b1111, list(range(7, 14)), bases_K13)

    n14a, out14a = build_D14_adv()
    assert is_sc(n14a, out14a)
    nq14a, nd14a, nsp14a, _ = qk_stats(n14a, out14a)
    assert (nd14a, nsp14a) == (0, 0)
    _, mi14a, mc14a = apply_upgraded_thm_2_1(n14a, out14a, 0b1111, list(range(7, 14)), bases_K13)
    print(f"  [PASS] 1.2 Thm 2.1 Audit: W9_GapA & W10_GapB refute weak 'at least one B_j hits A_1'; Repaired Thm 2.1' seals D14 (56 QKs, 0 SP, JSS {mi14},{mc14}) & SC D14_adv ({nq14a} QKs, 0 SP, JSS {mi14a},{mc14a}).")

    # 1.3 Theorem 3.1 (150 lifts)
    rng31 = random.Random(20631)
    t31 = t31_bk2 = t31_mK = 0
    while t31 < 150:
        nH = rng31.randint(4, 7)
        outH = [0] * nH
        if t31 % 5 == 0 and nH >= 6:
            outH[0] |= 1<<1; outH[1] |= 1<<2; outH[2] |= 1<<0
            for i in range(3, nH):
                outH[i] |= 1 << (3 + (i - 3 + 1) % (nH - 3))
        else:
            for u in range(nH):
                for v in range(nH):
                    if u != v and rng31.random() < 0.45:
                        outH[u] |= (1 << v)
        if not is_source_free(nH, outH):
            continue
        inH = in_masks(nH, outH)
        specs = []
        for ck in range(nH):
            nm_c = inH[ck] | (1 << ck)
            for _ in range(12):
                Ak = rng31.randint(1, (1 << nH) - 1)
                Uk = nm_c & ~Ak
                nm_Ak = 0
                m = Ak
                while m:
                    a = (m & -m).bit_length() - 1
                    nm_Ak |= inH[a]
                    m ^= (1 << a)
                cand_B = nm_Ak & ~Ak & ~Uk
                vB = 0
                m = cand_B
                while m:
                    b = (m & -m).bit_length() - 1
                    if (Uk & ~(outH[b] | inH[b])) == 0:
                        vB |= (1 << b)
                    m ^= (1 << b)
                if vB.bit_count() >= 2 or (t31 % 7 == 0):
                    specs.append((Ak, vB, ck))
                    break
        if not specs:
            continue
        muH = solve_jss_exact(nH, outH)
        if muH is None:
            continue
        chosen = rng31.sample(specs, min(len(specs), rng31.randint(1, 3)))
        if len(chosen) >= 2 and t31 % 3 == 0:
            chosen[1] = chosen[0]
        lift_half_blocker(nH, outH, muH, chosen, relaxed_2reach=False)
        t31 += 1
        if any(B.bit_count() >= 2 for _, B, _ in chosen): t31_bk2 += 1
        if len(chosen) >= 2: t31_mK += 1
    print(f"  [PASS] 1.3 Thm 3.1 Audit (AIRTIGHT): {t31}/150 exact Fraction lifts pass ({t31_bk2} |B_k|>=2, {t31_mK} |K|>=2).")

    # 1.4 Theorem 3.2 (120 lifts)
    rng32 = random.Random(20632)
    t32 = 0
    while t32 < 120:
        nH = rng32.randint(3, 6)
        outH = [0] * nH
        if t32 % 5 == 0 and nH == 6:
            outH[0] |= 1<<1; outH[1] |= 1<<2; outH[2] |= 1<<0
            outH[3] |= 1<<4; outH[4] |= 1<<5; outH[5] |= 1<<3
        else:
            for u in range(nH):
                for v in range(nH):
                    if u != v and rng32.random() < 0.45:
                        outH[u] |= (1 << v)
        if not is_source_free(nH, outH):
            continue
        muH = solve_jss_exact(nH, outH)
        if muH is None:
            continue
        specs = []
        for _ in range(rng32.randint(1, 3)):
            a = rng32.randrange(nH)
            dig = (1 << a) if rng32.choice([False, True]) else 0
            s_outs = [(1 << a) if rng32.choice([False, True]) else 0 for _ in range(rng32.randint(0, 3))]
            specs.append((1 << a, dig, s_outs, None, a))
        lift_hb_serial_star(nH, outH, muH, specs)
        t32 += 1
    print(f"  [PASS] 1.4 Thm 3.2 Audit (AIRTIGHT): {t32}/120 exact Fraction Serial-Star lifts pass.")

    print("\n=== SUITE 2: Target 2 — 3-Blocked-0-Covered Refutation & Upgraded Thm 2.1' ===")
    n15, out15 = build_D15_3blocked()
    nq15, nd15, nsp15, qks15 = qk_stats(n15, out15)
    assert (nq15, nd15, nsp15) == (56, 0, 0)
    # Verify 14 is 3-blocked-0-covered by EVERY triple of leaf bases on K U A
    for j in (1, 2, 3):
        bases_j = set(q & 0b1111111 for q in qks15 if (q & 0b1111) == (1 << j))
        assert len(bases_j) == 1
        B = next(iter(bases_j))
        assert ((n_plus_closed(out15, B) >> 14) & 1) == 0 and (out15[14] & B) != 0
    _, mi15, mc15 = apply_upgraded_thm_2_1(n15, out15, 0b1111, list(range(7, 15)), bases_K13)

    n16, out16 = build_D16_3blocked()
    nq16, nd16, nsp16, _ = qk_stats(n16, out16)
    assert (nd16, nsp16) == (0, 0)
    _, mi16, mc16 = apply_upgraded_thm_2_1(n16, out16, 0b1111, list(range(7, 16)), bases_K13)
    print(f"  [PASS] 2.1 Refuted 'no 2-blocked-0-covered P1': D15_3blocked (56 QKs, 0 SP) & D16_3blocked ({nq16} QKs, 0 SP); BOTH sealed by Upgraded Thm 2.1' (JSS {mi15},{mc15} and {mi16},{mc16}).")

    # 60 adversarial |K|=4 lifts with non-SF P1 and 2/3-blocked-0-covered vertices with residual half-blockers
    rng2 = random.Random(20602)
    for t in range(60):
        nF = rng2.randint(2, 6)
        nD = 7 + nF + 1
        outD = [0] * nD
        # K_{1,3} core on 0..6
        outD[4] |= (1<<0)|(1<<1)|(1<<5); outD[1] |= (1<<4)
        outD[5] |= (1<<0)|(1<<2)|(1<<6); outD[2] |= (1<<5)
        outD[6] |= (1<<0)|(1<<3)|(1<<4); outD[3] |= (1<<6)
        for p in range(7, nD):
            outD[0] |= (1 << p)
        # Random arbitrary P1 core on 7..7+nF-1 (often non-SF!)
        for u in range(7, 7 + nF):
            for v in range(7, 7 + nF):
                if u != v and rng2.random() < 0.35:
                    outD[u] |= (1 << v)
        # Add 3-blocked-0-covered vertex p* = nD-1 with residual half-blocker x in 7..7+nF-1
        pstar = nD - 1
        outD[pstar] |= (1<<4)|(1<<5)|(1<<6)
        x = rng2.randrange(7, 7 + nF)
        in_core = in_masks(nD, outD)
        nm_x = (in_core[x] & (((1 << nF) - 1) << 7)) | (1 << x)
        m = nm_x
        while m:
            u = (m & -m).bit_length() - 1
            outD[u] |= (1 << pstar)
            m ^= (1 << u)
        apply_upgraded_thm_2_1(nD, outD, 0b1111, list(range(7, nD)), bases_K13)
    print("  [PASS] 2.2 Upgraded Thm 2.1': 60/60 adversarial |K|=4 lifts (with non-SF P1 & 3-blocked-0-covered vertices) pass exact Fraction JSS.")

    print("\n=== SUITE 3: Target 3 — New Thm 3.1+ (Relaxed-2-Reach) & New Thm 3.3 (HB Serial-Star) ===")
    # 3.1 New Thm 3.1+ (150 lifts strictly outside Thm 3.1: at least one b in B_k \ N^-_H(A_k)!)
    rng31p = random.Random(206311)
    t31p = 0
    while t31p < 150:
        nH = rng31p.randint(5, 7)
        outH = [0] * nH
        for u in range(nH):
            for v in range(nH):
                if u != v and rng31p.random() < 0.35:
                    outH[u] |= (1 << v)
        if not is_source_free(nH, outH):
            continue
        inH = in_masks(nH, outH)
        found_spec = None
        for _ in range(30):
            Ak = rng31p.randint(1, (1 << nH) - 1)
            nm_Ak = 0
            m = Ak
            while m:
                a = (m & -m).bit_length() - 1
                nm_Ak |= inH[a]
                m ^= (1 << a)
            # Find b NOT in Ak and NOT in nm_Ak that satisfies relaxed 2-reach
            rel_B = 0
            for b in range(nH):
                if ((Ak | nm_Ak) >> b) & 1:
                    continue
                adj_b = outH[b] | inH[b] | (1 << b)
                ma = Ak
                while ma:
                    a = (ma & -ma).bit_length() - 1
                    nm_a = inH[a] | (1 << a)
                    nmm_a = 0
                    my = inH[a]
                    while my:
                        y = (my & -my).bit_length() - 1
                        nmm_a |= inH[y]
                        my ^= (1 << y)
                    if not ((nmm_a >> b) & 1) and ((nmm_a & ~nm_a) & ~adj_b) == 0:
                        rel_B |= (1 << b)
                        break
                    ma ^= (1 << a)
            if rel_B == 0:
                continue
            # Try |Bk|=1 (using a relaxed b) or |Bk|>=2 with half-blocker ck
            b0 = (rel_B & -rel_B).bit_length() - 1
            if t31p % 2 == 0:
                found_spec = (Ak, 1 << b0, None)
                break
            else:
                for ck in range(nH):
                    Uk = (inH[ck] | (1 << ck)) & ~Ak
                    if (Uk >> b0) & 1:
                        continue
                    if Uk & ~(outH[b0] | inH[b0]):
                        continue
                    # Add another eligible b (from nm_Ak or rel_B) complete to Uk
                    cand = (nm_Ak | rel_B) & ~Ak & ~Uk & ~(1 << b0)
                    m = cand
                    while m:
                        b1 = (m & -m).bit_length() - 1
                        if (Uk & ~(outH[b1] | inH[b1])) == 0:
                            found_spec = (Ak, (1 << b0) | (1 << b1), ck)
                            break
                        m ^= (1 << b1)
                    if found_spec:
                        break
                if found_spec:
                    break
        if not found_spec:
            continue
        muH = solve_jss_exact(nH, outH)
        if muH is None:
            continue
        lift_half_blocker(nH, outH, muH, [found_spec], relaxed_2reach=True)
        t31p += 1
    print(f"  [PASS] 3.1 New Thm 3.1+ (Relaxed-2-Reach Half-Blocker Lift): {t31p}/150 strict (non-Thm-3.1) exact Fraction lifts pass.")

    # 3.2 New Thm 3.3 (120 lifts strictly outside Thm 3.2: |A_k|>=2 or B_S != 0!)
    rng33 = random.Random(20633)
    t33 = 0
    while t33 < 120:
        nH = rng33.randint(5, 7)
        outH = [0] * nH
        for u in range(nH):
            for v in range(nH):
                if u != v and rng33.random() < 0.45:
                    outH[u] |= (1 << v)
        if not is_source_free(nH, outH):
            continue
        inH = in_masks(nH, outH)
        spec = None
        for _ in range(25):
            Ak = rng33.randint(1, (1 << nH) - 1)
            # Check Cond 1
            c_opt = None
            if Ak.bit_count() >= 2:
                for c in range(nH):
                    nm_c = inH[c] | (1 << c)
                    if nm_c & Ak:
                        continue
                    ok = True
                    ma = Ak
                    while ma:
                        a = (ma & -ma).bit_length() - 1
                        if nm_c & ~(outH[a] | inH[a]):
                            ok = False
                            break
                        ma ^= (1 << a)
                    if ok:
                        c_opt = c
                        break
                if c_opt is None:
                    continue
            # Check Cond 2: pick d in Ak and build non-empty BS complete to W = N^-_H[d]\Ak
            ma = Ak
            while ma:
                d = (ma & -ma).bit_length() - 1
                W = (inH[d] | (1 << d)) & ~Ak
                cand_BS = ((1 << nH) - 1) & ~Ak & ~W
                vBS = 0
                mb = cand_BS
                while mb:
                    b = (mb & -mb).bit_length() - 1
                    if (W & ~(outH[b] | inH[b])) == 0:
                        vBS |= (1 << b)
                    mb ^= (1 << b)
                if vBS != 0 or Ak.bit_count() >= 2:
                    dig = Ak if rng33.choice([False, True]) else 0
                    s_outs = [vBS | (Ak if rng33.choice([False, True]) else 0)]
                    if rng33.choice([False, True]):
                        s_outs.append(0) # add a sink leaf too
                    spec = (Ak, dig, s_outs, c_opt, d)
                    break
                ma ^= (1 << d)
            if spec:
                break
        if not spec:
            continue
        muH = solve_jss_exact(nH, outH)
        if muH is None:
            continue
        lift_hb_serial_star(nH, outH, muH, [spec])
        t33 += 1
    print(f"  [PASS] 3.2 New Thm 3.3 (Half-Blocker Serial-Star Lift): {t33}/120 strict (non-Thm-3.2) exact Fraction lifts pass.")

    print("\nALL 3 SUITES (8 CHECKS) PASSED WITH EXACT INTEGER / FRACTION ARITHMETIC.")

if __name__ == "__main__":
    main()
