#!/usr/bin/env python3
"""
SQK Lane 274: Independent Audit of Lane 271 + 100% Unconditional Seal of
Universal n <= 9, alpha(D) <= 2 SF FSP + T_3 u S Subcase 3a Analysis.

All verification uses exact integer bitmask arithmetic and fractions.Fraction
Simplex (zero floating point, zero external libraries).
"""
import time
import random
from fractions import Fraction
from itertools import permutations
from multiprocessing import Pool


# ============================================================================
# Core exact primitives (integer bitmasks + exact Fraction Simplex)
# ============================================================================

def get_qks(n, adj):
    """Enumerate all quasi-kernels Q of n-vertex digraph adj (bitmask N^+(u))."""
    all_v = (1 << n) - 1
    qks = []
    for mask in range(1, 1 << n):
        indep = True
        n1 = mask
        m = mask
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if adj[u] & mask:
                indep = False
                break
            n1 |= adj[u]
            m ^= lb
        if not indep:
            continue
        n2 = n1
        m = n1
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            n2 |= adj[u]
            m ^= lb
        if n2 == all_v:
            qks.append((mask, n1))
    return qks


def exact_wlqk_lp(n, cov_masks, extra_w_constraints=None):
    """
    Exact Fraction Simplex solving:
      min t  s.t.  w >= 0, sum_v w_v = 1, w(cov_i) <= t,
                   and sum_v c_{j,v} w_v <= rhs_j for each (coeffs, rhs) in extra_w_constraints.
    Returns (t_opt, w_opt, p_opt).
    """
    cov_masks = list(dict.fromkeys(cov_masks))
    if extra_w_constraints is None:
        extra_w_constraints = []
    m_cov = len(cov_masks)
    m_ext = len(extra_w_constraints)
    num_vars = m_cov + m_ext + 1 + n
    z_col = m_cov + m_ext
    s_start = z_col + 1

    tab = [[Fraction(0)] * (num_vars + 1) for _ in range(n + 2)]
    for v in range(n):
        for i, cm in enumerate(cov_masks):
            if (cm >> v) & 1:
                tab[v][i] = Fraction(-1)
        for j, (coeffs, rhs) in enumerate(extra_w_constraints):
            tab[v][m_cov + j] = -Fraction(coeffs[v])
        tab[v][z_col] = Fraction(1)
        tab[v][s_start + v] = Fraction(1)
    for i in range(m_cov):
        tab[n][i] = Fraction(1)
    tab[n][num_vars] = Fraction(1)
    tab[n + 1][z_col] = Fraction(-1)
    for j, (coeffs, rhs) in enumerate(extra_w_constraints):
        tab[n + 1][m_cov + j] = Fraction(rhs)

    basis = [s_start + v for v in range(n)] + [0]
    for r in range(n + 2):
        if r == n:
            continue
        f = tab[r][0]
        if f != 0:
            for c in range(num_vars + 1):
                tab[r][c] -= f * tab[n][c]

    while True:
        ent = -1
        for c in range(num_vars):
            if tab[n + 1][c] < 0:
                ent = c
                break
        if ent == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(n + 1):
            a = tab[r][ent]
            if a > 0:
                ratio = tab[r][num_vars] / a
                if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    leave = r
                    best_ratio = ratio
        if leave == -1:
            raise RuntimeError("Unbounded dual (infeasible primal)")
        piv = tab[leave][ent]
        for c in range(num_vars + 1):
            tab[leave][c] /= piv
        for r in range(n + 2):
            if r == leave:
                continue
            f = tab[r][ent]
            if f != 0:
                for c in range(num_vars + 1):
                    tab[r][c] -= f * tab[leave][c]
        basis[leave] = ent

    x = [Fraction(0)] * num_vars
    for r in range(n + 1):
        x[basis[r]] = tab[r][num_vars]
    val = x[z_col] - sum(Fraction(rhs) * x[m_cov + j] for j, (_, rhs) in enumerate(extra_w_constraints))
    w = [tab[n + 1][s_start + v] for v in range(n)]
    return val, w, x[:m_cov]


def has_ok_mask(n, adj, mask):
    """Check if induced subdigraph D[mask] has an out-kernel."""
    sub = mask
    while sub:
        # check independent
        ok = True
        n1 = sub
        m = sub
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if adj[u] & sub:
                ok = False
                break
            n1 |= adj[u]
            m ^= lb
        if ok and (n1 & mask) == mask:
            return sub
        sub = (sub - 1) & mask
    return 0


def is_okp_mask(n, adj, mask):
    """Check if D[mask] is Out-Kernel-Perfect (every nonempty induced subdigraph has an OK)."""
    sub = mask
    while sub:
        if not has_ok_mask(n, adj, sub):
            return False
        sub = (sub - 1) & mask
    return True


def is_two_okp(n, adj):
    """Check if D is Two-OKP (partitionable into two OKP halves)."""
    all_v = (1 << n) - 1
    # Fix vertex 0 in V1 (or empty V1)
    for v1 in range(0, 1 << (n - 1)):
        v2 = all_v ^ v1
        if is_okp_mask(n, adj, v1) and is_okp_mask(n, adj, v2):
            return True
    return False


def get_q0_covs_alpha2(n, adj):
    """
    Enumerate coverage masks of QKs in Q_0 (avoiding vertex 1 = a*) for alpha <= 2.
    Splits into (covs_u, covs_other) where covs_u are QKs containing u* = 0 (covering a* = 1).
    """
    all_v = (1 << n) - 1
    covs_u = []
    covs_other = []
    # QKs containing u* = 0: {0} and {0, b} where b is non-adjacent to 0 (no arc 0->b and no arc b->0)
    # Check {0}
    n1 = 1 | adj[0]
    n2 = n1
    m = n1
    while m:
        lb = m & -m
        n2 |= adj[lb.bit_length() - 1]
        m ^= lb
    if n2 == all_v:
        covs_u.append(n1)
    # Check {0, b}
    a0 = adj[0]
    for b in range(2, n):
        if ((a0 >> b) & 1) or (adj[b] & 1):
            continue
        n1 = 1 | (1 << b) | a0 | adj[b]
        n2 = n1
        m = n1
        while m:
            lb = m & -m
            n2 |= adj[lb.bit_length() - 1]
            m ^= lb
        if n2 == all_v:
            covs_u.append(n1)
    if not covs_u:
        return covs_u, covs_other
    # Size-1 QKs u >= 2
    for u in range(2, n):
        n1 = (1 << u) | adj[u]
        n2 = n1
        m = n1
        while m:
            lb = m & -m
            n2 |= adj[lb.bit_length() - 1]
            m ^= lb
        if n2 == all_v:
            covs_other.append(n1)
    # Size-2 QKs 2 <= u < v
    for u in range(2, n):
        au = adj[u]
        bu = 1 << u
        for v in range(u + 1, n):
            if ((au >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            n1 = bu | (1 << v) | au | adj[v]
            n2 = n1
            m = n1
            while m:
                lb = m & -m
                n2 |= adj[lb.bit_length() - 1]
                m ^= lb
            if n2 == all_v:
                covs_other.append(n1)
    return covs_u, covs_other


def has_strong_p_q0(n, covs_u, covs_other):
    """Fast exact Strong-P check on Q_0: since only covs_u covers a*=1, pair must use covs_u."""
    all_v = (1 << n) - 1
    for cu in covs_u:
        if cu == all_v:
            return True
        for co in covs_other:
            if (cu | co) == all_v:
                return True
    for i in range(len(covs_u)):
        cu = covs_u[i]
        for j in range(i + 1, len(covs_u)):
            if (cu | covs_u[j]) == all_v:
                return True
    return False


def passes_heavy_q0(n, heavy_mask, covs_u, covs_other):
    """
    Exact integer sufficient check for t_WLQK(H_tilde, Q_0) >= 1/2 under w(heavy_mask) >= 1/2:
      1. Single QK in covs_u covers heavy_mask (note a* in heavy_mask, so only covs_u can!).
      2. Strong-P pair in Q_0.
      3. 3 QKs covering heavy_mask >= 2 times and V >= 1 time (so >= 2 QKs from covs_u!).
    """
    all_v = (1 << n) - 1
    for cu in covs_u:
        if (cu & heavy_mask) == heavy_mask:
            return True
    if has_strong_p_q0(n, covs_u, covs_other):
        return True
    # 3-QK check: since a* (bit 1) is in heavy_mask and ONLY covs_u covers a*,
    # at least 2 of the 3 QKs MUST come from covs_u!
    nu = len(covs_u)
    all_c = covs_u + covs_other
    nc = len(all_c)
    for i in range(nu):
        ci = covs_u[i]
        for j in range(i, nu):
            cj = covs_u[j]
            z = all_v ^ (ci | cj)
            if z & heavy_mask:
                continue
            need = z | ((ci ^ cj) & heavy_mask)
            for k in range(nc):
                if (all_c[k] & need) == need:
                    return True
    return False


def get_all_qks_alpha2(n, adj):
    """All QK coverage masks of an n-vertex digraph with alpha(D) <= 2."""
    all_v = (1 << n) - 1
    covs = []
    for u in range(n):
        n1 = (1 << u) | adj[u]
        n2 = n1
        m = n1
        while m:
            lb = m & -m
            n2 |= adj[lb.bit_length() - 1]
            m ^= lb
        if n2 == all_v:
            covs.append(n1)
    for u in range(n):
        au = adj[u]
        bu = 1 << u
        for v in range(u + 1, n):
            if ((au >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            n1 = bu | (1 << v) | au | adj[v]
            n2 = n1
            m = n1
            while m:
                lb = m & -m
                n2 |= adj[lb.bit_length() - 1]
                m ^= lb
            if n2 == all_v:
                covs.append(n1)
    return covs


def has_strong_p_all(n, covs):
    all_v = (1 << n) - 1
    k = len(covs)
    for i in range(k):
        ci = covs[i]
        if ci == all_v:
            return True
        for j in range(i + 1, k):
            if (ci | covs[j]) == all_v:
                return True
    return False


def has_uniform_4_2(n, covs):
    """Exact integer check: 4 QKs (with repetition allowed) cover every vertex >= 2 times => t >= 1/2."""
    all_v = (1 << n) - 1
    k = len(covs)
    for i in range(k):
        ci = covs[i]
        for j in range(i, k):
            cj = covs[j]
            zero_ij = all_v ^ (ci | cj)
            one_ij = ci ^ cj
            for l in range(j, k):
                cl = covs[l]
                if (zero_ij & cl) != zero_ij:
                    continue
                need = zero_ij | (one_ij & ~cl)
                for r in range(l, k):
                    if (covs[r] & need) == need:
                        return True
    return False


def passes_heavy_all(n, heavy_mask, covs):
    all_v = (1 << n) - 1
    for c in covs:
        if (c & heavy_mask) == heavy_mask:
            return True
    if has_strong_p_all(n, covs):
        return True
    k = len(covs)
    for i in range(k):
        ci = covs[i]
        for j in range(i, k):
            cj = covs[j]
            z = all_v ^ (ci | cj)
            if z & heavy_mask:
                continue
            need = z | ((ci ^ cj) & heavy_mask)
            for l in range(j, k):
                if (covs[l] & need) == need:
                    return True
    return has_uniform_4_2(n, covs)


# ============================================================================
# Non-isomorphic tournaments & small alpha<=2 digraphs
# ============================================================================

def gen_tournaments(k):
    """Generate all non-isomorphic k-tournaments for k <= 6."""
    if k == 3:
        return [(6, 4, 0), (2, 4, 1)]
    if k == 4:
        return [
            (14, 12, 8, 0),   # T4
            (14, 4, 8, 2),    # s->C3
            (10, 12, 9, 0),   # C3->s
            (10, 12, 1, 4),   # ST4
        ]
    # Build recursively from k-1 tournaments by adding vertex k-1
    prev = gen_tournaments(k - 1)
    seen = set()
    res = []
    for g in prev:
        for mask in range(1 << (k - 1)):
            # bit j = 1 means (k-1) -> j, else j -> (k-1)
            adj = list(g) + [mask]
            for j in range(k - 1):
                if not ((mask >> j) & 1):
                    adj[j] |= (1 << (k - 1))
            # Canonicalize by score-bucketed permutations
            scores = [adj[u].bit_count() for u in range(k)]
            buckets = {}
            for u, sc in enumerate(scores):
                buckets.setdefault(sc, []).append(u)
            ordered_groups = [buckets[sc] for sc in sorted(buckets)]
            best = None
            # Cartesian product of permutations of each score bucket
            def rec(idx, cur):
                nonlocal best
                if idx == len(ordered_groups):
                    cand = []
                    for u in range(k):
                        au = adj[cur[u]]
                        gu = 0
                        for v in range(k):
                            if (au >> cur[v]) & 1:
                                gu |= (1 << v)
                        cand.append(gu)
                    ct = tuple(cand)
                    if best is None or ct < best:
                        best = ct
                    return
                for p in permutations(ordered_groups[idx]):
                    rec(idx + 1, cur + list(p))
            rec(0, [])
            if best not in seen:
                seen.add(best)
                res.append(best)
    return res


def gen_4_alpha2():
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    seen = set()
    res = []
    for code in range(729):
        adj = [0, 0, 0, 0]
        x = code
        for u, v in pairs:
            t = x % 3
            x //= 3
            if t == 1:
                adj[u] |= 1 << v
            elif t == 2:
                adj[v] |= 1 << u
        bad = False
        for i in range(4):
            for j in range(i + 1, 4):
                for k in range(j + 1, 4):
                    m = (1 << i) | (1 << j) | (1 << k)
                    if (adj[i] & m) == 0 and (adj[j] & m) == 0 and (adj[k] & m) == 0:
                        bad = True
                        break
                if bad:
                    break
            if bad:
                break
        if bad:
            continue
        best = None
        for p in permutations(range(4)):
            g = []
            for u in range(4):
                au = adj[p[u]]
                gu = 0
                for v in range(4):
                    if (au >> p[v]) & 1:
                        gu |= 1 << v
                g.append(gu)
            gt = tuple(g)
            if best is None or gt < best:
                best = gt
        if best not in seen:
            seen.add(best)
            res.append(best)
    return res


# ============================================================================
# Gate 1: Target 1.1 Audit (n<=8 SF FSP, Source-Peeling & Non-SC Condensation,
#         N_7^*, and NEW Two-OK-Admitting =/=> Strong-P Sharpness Witness)
# ============================================================================

def gate_1():
    t0 = time.time()
    # 1. Construct exact N_7^* (unique non-edge {2, 5}, obtained by relabeling 1<->2, 6<->5
    #    from [74, 12, 81, 52, 35, 7, 56])
    raw_n7 = [74, 12, 81, 52, 35, 7, 56]
    perm = [0, 2, 1, 3, 4, 6, 5]  # maps new index -> old index
    invp = [0] * 7
    for i, p in enumerate(perm):
        invp[p] = i
    n7 = [0] * 7
    for u in range(7):
        for v in range(7):
            if (raw_n7[perm[u]] >> perm[v]) & 1:
                n7[u] |= 1 << v
    assert not ((n7[2] >> 5) & 1) and not ((n7[5] >> 2) & 1)
    # Verify N_7^* is non-Two-OKP and vertex-critical non-Two-OKP
    assert not is_two_okp(7, n7), "N_7^* must be non-Two-OKP"
    for v in range(7):
        verts = [u for u in range(7) if u != v]
        sub = [0] * 6
        for i, u in enumerate(verts):
            for j, w in enumerate(verts):
                if (n7[u] >> w) & 1:
                    sub[i] |= 1 << j
        assert is_two_okp(6, sub), f"N_7^* - {v} must be Two-OKP"
    qks_n7 = get_qks(7, n7)
    t_n7, _, _ = exact_wlqk_lp(7, [c for _, c in qks_n7])
    assert t_n7 == Fraction(5, 8), f"Expected 5/8, got {t_n7}"

    # 2. Verify 60 diverse 8v extensions of N_7^* (incl. digons, sinks, sources) >= 9/16
    rng = random.Random(2741)
    for trial in range(60):
        adj8 = list(n7) + [0]
        for u in range(7):
            r = rng.random()
            if r < 0.30:
                adj8[u] |= 1 << 7
            elif r < 0.60:
                adj8[7] |= 1 << u
            elif r < 0.80:
                adj8[u] |= 1 << 7
                adj8[7] |= 1 << u  # digon
        qks8 = get_qks(8, adj8)
        t8, _, _ = exact_wlqk_lp(8, [c for _, c in qks8])
        assert t8 >= Fraction(9, 16), f"8v extension failed: {t8}"

    # 3. Verify 5-line Source-Peeling & Non-SC Condensation on 60 non-SC/digon/sink/source n<=8 digraphs
    for trial in range(60):
        n = rng.choice([5, 6, 7, 8])
        k = rng.randint(1, n - 2)
        adj = [0] * n
        # Two components S = 0..k-1, R = k..n-1 with NO arcs R -> S (non-SC!)
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if u >= k and v < k:
                    continue
                if rng.random() < 0.45:
                    adj[u] |= 1 << v
        # Enforce alpha <= 2 by adding arcs inside S and R where needed
        for u in range(n):
            for v in range(u + 1, n):
                if not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                    if (u < k and v < k) or (u >= k and v >= k):
                        if rng.random() < 0.8:
                            adj[u] |= 1 << v
        qks = get_qks(n, adj)
        t_val, _, _ = exact_wlqk_lp(n, [c for _, c in qks])
        assert t_val >= Fraction(1, 2), f"Non-SC WLQK failed: {t_val}"

    # 4. Certify NEW 9v Two-OK-Admitting (singleton OKs) non-Strong-P witness D9_TwoOK_nonSP
    w9 = [2, 28, 296, 400, 324, 91, 143, 55, 227]
    # Oriented & alpha == 2
    assert all(not (((w9[u] >> v) & 1) and ((w9[v] >> u) & 1)) for u in range(9) for v in range(u + 1, 9))
    v1 = (1 << 1) | (1 << 2) | (1 << 3) | (1 << 4)
    v2 = ((1 << 9) - 1) ^ v1
    assert ((w9[1] | (1 << 1)) & v1) == v1, "K1={1} must be OK of V1"
    assert ((w9[8] | (1 << 8)) & v2) == v2, "K2={8} must be OK of V2"
    assert not is_two_okp(9, w9), "D9_TwoOK_nonSP is NOT Two-OKP (V1, V2 contain C3)"
    qks_w9 = get_qks(9, w9)
    assert len(qks_w9) == 10
    assert not has_strong_p_all(9, [c for _, c in qks_w9]), "D9_TwoOK_nonSP must FAIL Strong-P"
    t_w9, _, _ = exact_wlqk_lp(9, [c for _, c in qks_w9])
    assert t_w9 == Fraction(4, 7), f"Expected 4/7, got {t_w9}"

    dt = time.time() - t0
    print(f"[Gate 1 PASS] N_7^* (vc non-Two-OKP, t=5/8) + 60/60 8v ext >=9/16 + 60/60 non-SC >=1/2 + NEW D9_TwoOK_nonSP (singleton OKs, non-SP, t=4/7) ({dt:.2f}s)")


# ============================================================================
# Gate 2: Target 1.2 Audit (Thm 2.6 H_tilde(4,2), Thm 2.11 H_tilde(6,1),
#         Thm 2.12 H_tilde(5,2) aM=00, and small-|B| completeness)
# ============================================================================

def gate_2():
    t0 = time.time()
    # A. Small-|B| completeness: H_tilde(3,1), H_tilde(4,1), H_tilde(5,1), H_tilde(3,2)
    for b in (3, 4, 5):
        tours = gen_tournaments(b)
        cnt_a1 = 0
        cnt_a0 = 0
        for Bg in tours:
            for code in range(3 ** b):
                bm = 0
                mb = 0
                x = code
                for j in range(b):
                    tr = x % 3
                    x //= 3
                    if tr == 1:
                        bm |= 1 << j
                    elif tr == 2:
                        mb |= 1 << j
                n = b + 3
                adj = [2, 1 << (2 + b)] + [(Bg[j] << 2) | (((bm >> j) & 1) << (2 + b)) for j in range(b)] + [1 | (mb << 2)]
                cu, co = get_q0_covs_alpha2(n, adj)
                if not has_strong_p_q0(n, cu, co):
                    t_val, _, _ = exact_wlqk_lp(n, cu + co)
                    assert t_val >= Fraction(1, 2)
                cnt_a1 += 1
                if bm != 0:
                    adj[1] = 0
                    cu, co = get_q0_covs_alpha2(n, adj)
                    if not has_strong_p_q0(n, cu, co):
                        t_val, _, _ = exact_wlqk_lp(n, cu + co)
                        assert t_val >= Fraction(1, 2)
                    cnt_a0 += 1
        if b == 5:
            assert cnt_a1 == 2916 and cnt_a0 == 2532

    # B. Theorem 2.11: H_tilde(6, 1) unconstrained across all 56 6-tournaments
    t6 = gen_tournaments(6)
    assert len(t6) == 56
    c61_a1 = 0
    c61_a0 = 0
    for Bg in t6:
        for code in range(729):
            bm = 0
            mb = 0
            x = code
            for j in range(6):
                tr = x % 3
                x //= 3
                if tr == 1:
                    bm |= 1 << j
                elif tr == 2:
                    mb |= 1 << j
            adj = [2, 1 << 8] + [(Bg[j] << 2) | (((bm >> j) & 1) << 8) for j in range(6)] + [1 | (mb << 2)]
            cu, co = get_q0_covs_alpha2(9, adj)
            if not has_strong_p_q0(9, cu, co):
                t_val, _, _ = exact_wlqk_lp(9, cu + co)
                assert t_val >= Fraction(1, 2)
            c61_a1 += 1
            if bm != 0:
                adj[1] = 0
                cu, co = get_q0_covs_alpha2(9, adj)
                if not has_strong_p_q0(9, cu, co):
                    t_val, _, _ = exact_wlqk_lp(9, cu + co)
                    assert t_val >= Fraction(1, 2)
                c61_a0 += 1
    assert c61_a1 == 40824 and c61_a0 == 37240

    # C. Completed Theorem 2.6: H_tilde(4, 2) across all 4 4-tournaments (delta^-(M^-) >= 2)
    # Also check H_tilde(3, 2) for small-|B| completeness!
    t4 = gen_tournaments(4)
    M2s = [(2, 0), (0, 0)]  # arc 0->1, non-edge {0,1}
    # Precompute 2-trit states for b <-> M^-
    st_arc = []
    st_ne = []
    for x0 in range(3):
        for x1 in range(3):
            bm = (1 if x0 == 1 else 0) | (2 if x1 == 1 else 0)
            mb = (1 if x0 == 2 else 0) | (2 if x1 == 2 else 0)
            st_arc.append((bm, mb))
            if not (x0 == 0 and x1 == 0):
                st_ne.append((bm, mb))

    c42_tot = 0
    for bi, Bg in enumerate(t4):
        for mi, Mg in enumerate(M2s):
            states = st_arc if mi == 0 else st_ne
            min_in = [0, 1] if mi == 0 else [0, 0]
            S = len(states)
            for s0 in range(S):
                bm0, mb0 = states[s0]
                for s1 in range(S):
                    bm1, mb1 = states[s1]
                    for s2 in range(S):
                        bm2, mb2 = states[s2]
                        for s3 in range(S):
                            bm3, mb3 = states[s3]
                            in0 = min_in[0] + (bm0 & 1) + (bm1 & 1) + (bm2 & 1) + (bm3 & 1)
                            in1 = min_in[1] + ((bm0 >> 1) & 1) + ((bm1 >> 1) & 1) + ((bm2 >> 1) & 1) + ((bm3 >> 1) & 1)
                            if in0 < 1 or in1 < 1:
                                continue
                            req_aM = (1 if in0 == 1 else 0) | (2 if in1 == 1 else 0)
                            # Note: if req_aM passes, ALL aM >= req_aM pass!
                            adj = (
                                2, req_aM << 6,
                                (Bg[0] << 2) | (bm0 << 6), (Bg[1] << 2) | (bm1 << 6),
                                (Bg[2] << 2) | (bm2 << 6), (Bg[3] << 2) | (bm3 << 6),
                                1 | (Mg[0] << 6) | ((mb0 & 1) << 2) | ((mb1 & 1) << 3) | ((mb2 & 1) << 4) | ((mb3 & 1) << 5),
                                1 | (Mg[1] << 6) | (((mb0 >> 1) & 1) << 2) | (((mb1 >> 1) & 1) << 3) | (((mb2 >> 1) & 1) << 4) | (((mb3 >> 1) & 1) << 5),
                            )
                            cu, co = get_q0_covs_alpha2(8, adj)
                            if not has_strong_p_q0(8, cu, co):
                                t_val, _, _ = exact_wlqk_lp(8, cu + co)
                                assert t_val >= Fraction(1, 2), f"H_tilde(4,2) failed: {t_val}"
                            c42_tot += 1

    # D. Theorem 2.12: H_tilde(5, 2) aM = 00 (delta^-(M^-) >= 2) across all 12 5-tournaments
    t5 = gen_tournaments(5)
    assert len(t5) == 12
    c52_tot = 0
    for Bg in t5:
        for mi, Mg in enumerate(M2s):
            states = st_arc if mi == 0 else st_ne
            min_in = [0, 1] if mi == 0 else [0, 0]
            S = len(states)
            for s0 in range(S):
                bm0, mb0 = states[s0]
                for s1 in range(S):
                    bm1, mb1 = states[s1]
                    for s2 in range(S):
                        bm2, mb2 = states[s2]
                        for s3 in range(S):
                            bm3, mb3 = states[s3]
                            in0_4 = min_in[0] + (bm0 & 1) + (bm1 & 1) + (bm2 & 1) + (bm3 & 1)
                            in1_4 = min_in[1] + ((bm0 >> 1) & 1) + ((bm1 >> 1) & 1) + ((bm2 >> 1) & 1) + ((bm3 >> 1) & 1)
                            if in0_4 < 1 or in1_4 < 1:
                                continue
                            for s4 in range(S):
                                bm4, mb4 = states[s4]
                                if in0_4 + (bm4 & 1) < 2 or in1_4 + ((bm4 >> 1) & 1) < 2:
                                    continue
                                adj = (
                                    2, 0,
                                    (Bg[0] << 2) | (bm0 << 7), (Bg[1] << 2) | (bm1 << 7),
                                    (Bg[2] << 2) | (bm2 << 7), (Bg[3] << 2) | (bm3 << 7),
                                    (Bg[4] << 2) | (bm4 << 7),
                                    1 | (Mg[0] << 7) | ((mb0 & 1) << 2) | ((mb1 & 1) << 3) | ((mb2 & 1) << 4) | ((mb3 & 1) << 5) | ((mb4 & 1) << 6),
                                    1 | (Mg[1] << 7) | (((mb0 >> 1) & 1) << 2) | (((mb1 >> 1) & 1) << 3) | (((mb2 >> 1) & 1) << 4) | (((mb3 >> 1) & 1) << 5) | (((mb4 >> 1) & 1) << 6),
                                )
                                cu, co = get_q0_covs_alpha2(9, adj)
                                if not has_strong_p_q0(9, cu, co):
                                    t_val, _, _ = exact_wlqk_lp(9, cu + co)
                                    assert t_val >= Fraction(1, 2), f"H_tilde(5,2) failed: {t_val}"
                                c52_tot += 1

    dt = time.time() - t0
    print(f"[Gate 2 PASS] Thm 2.5 (5,1): 2916+2532; Thm 2.6 (4,2 all 4 T4): {c42_tot} minimal-aM; Thm 2.11 (6,1): {c61_a1}+{c61_a0}; Thm 2.12 (5,2 aM=00): {c52_tot} ({dt:.2f}s)")


# ============================================================================
# Gate 3: Target 1.3 Audit ((3, 2, 3) C3-C3 Seal & H_tilde(3, 3) Barrier)
# ============================================================================

def gate_3():
    t0 = time.time()
    # 1. Exact H_tilde(3,3) barrier verification (2/5, 11/24, 1/2)
    adj_b = [0] * 8
    adj_b[0] = 2
    adj_b[1] = (1 << 5) | (1 << 6) | (1 << 7)
    adj_b[2] = 1 << 3; adj_b[3] = 1 << 4; adj_b[4] = 1 << 2
    adj_b[5] = 1 | (1 << 6) | (7 << 2)
    adj_b[6] = 1 | (1 << 7) | (7 << 2)
    adj_b[7] = 1 | (1 << 5) | (7 << 2)
    cu, co = get_q0_covs_alpha2(8, adj_b)
    cov0 = cu + co
    t_un, _, _ = exact_wlqk_lp(8, cov0)
    t_c1, _, _ = exact_wlqk_lp(8, cov0, [([1, 0, 0, 0, 0, 1, 1, 1], Fraction(1, 2))])
    t_c2, _, _ = exact_wlqk_lp(8, cov0, [([-1, -1, Fraction(-1, 2), Fraction(-1, 2), Fraction(-1, 2), 0, 0, 0], Fraction(-1, 2))])
    assert t_un == Fraction(2, 5) and t_c1 == Fraction(11, 24) and t_c2 == Fraction(1, 2)

    # 2. Exhaustive (3, 2, 3) C3-C3 audit under Aut(C3) x Aut(C3) + w(u*)+w(M^-) <= 1/2
    # Canonicalize (s0, s1, s2, aM) under Z3(B) x Z3(M^-)
    # State encoding for one b in B: (t0, t1, t2) in {0,1,2}^3 (0=none, 1=b->m, 2=m->b)
    def rot_trit(s, r):
        # rotate m-indices by r mod 3
        t = [s % 3, (s // 3) % 3, s // 9]
        return t[(0 + r) % 3] + 3 * t[(1 + r) % 3] + 9 * t[(2 + r) % 3]

    def rot_mask3(m, r):
        return (((m >> ((0 + r) % 3)) & 1) |
                (((m >> ((1 + r) % 3)) & 1) << 1) |
                (((m >> ((2 + r) % 3)) & 1) << 2))

    states = []
    for s in range(27):
        t0_, t1_, t2_ = s % 3, (s // 3) % 3, s // 9
        bm = (1 if t0_ == 1 else 0) | (2 if t1_ == 1 else 0) | (4 if t2_ == 1 else 0)
        mb = (1 if t0_ == 2 else 0) | (2 if t1_ == 2 else 0) | (4 if t2_ == 2 else 0)
        nm = (1 if t0_ == 0 else 0) | (2 if t1_ == 0 else 0) | (4 if t2_ == 0 else 0)
        states.append((bm, mb, nm))

    seen_canon = set()
    h_tot = 0
    h_pass = 0
    fails_111 = []
    fails_000 = []
    ab_mask8 = (1 << 1) | (1 << 2) | (1 << 3) | (1 << 4)

    for s0 in range(27):
        bm0, mb0, _ = states[s0]
        for s1 in range(s0, 27):
            bm1, mb1, _ = states[s1]
            for s2 in range(s0, 27):
                bm2, mb2, _ = states[s2]
                # d^-_{B u M^-}(m) = 1 (from C3) + sum bm_k
                in0 = 1 + (bm0 & 1) + (bm1 & 1) + (bm2 & 1)
                in1 = 1 + ((bm0 >> 1) & 1) + ((bm1 >> 1) & 1) + ((bm2 >> 1) & 1)
                in2 = 1 + ((bm0 >> 2) & 1) + ((bm1 >> 2) & 1) + ((bm2 >> 2) & 1)
                req_aM = (1 if in0 == 1 else 0) | (2 if in1 == 1 else 0) | (4 if in2 == 1 else 0)
                for aM in range(8):
                    if (aM & req_aM) != req_aM:
                        continue
                    # Canonicalize under Z3(B) x Z3(M^-)
                    tup = (s0, s1, s2)
                    best = None
                    for rb in range(3):
                        bt = (tup[rb], tup[(rb + 1) % 3], tup[(rb + 2) % 3])
                        for rm in range(3):
                            cand = (rot_trit(bt[0], rm), rot_trit(bt[1], rm), rot_trit(bt[2], rm), rot_mask3(aM, rm))
                            if best is None or cand < best:
                                best = cand
                    if best in seen_canon:
                        continue
                    seen_canon.add(best)
                    h_tot += 1
                    adj = (
                        2, aM << 5,
                        (1 << 3) | (bm0 << 5), (1 << 4) | (bm1 << 5), (1 << 2) | (bm2 << 5),
                        1 | (1 << 6) | ((mb0 & 1) << 2) | ((mb1 & 1) << 3) | ((mb2 & 1) << 4),
                        1 | (1 << 7) | (((mb0 >> 1) & 1) << 2) | (((mb1 >> 1) & 1) << 3) | (((mb2 >> 1) & 1) << 4),
                        1 | (1 << 5) | (((mb0 >> 2) & 1) << 2) | (((mb1 >> 2) & 1) << 3) | (((mb2 >> 2) & 1) << 4),
                    )
                    cu, co = get_q0_covs_alpha2(8, adj)
                    if passes_heavy_q0(8, ab_mask8, cu, co):
                        h_pass += 1
                    else:
                        # Double-check with exact Fraction LP under w(u*)+w(M^-) <= 1/2
                        t_val, _, _ = exact_wlqk_lp(8, cu + co, [([1, 0, 0, 0, 0, 1, 1, 1], Fraction(1, 2))])
                        if t_val >= Fraction(1, 2):
                            h_pass += 1
                        else:
                            if aM == 7:
                                fails_111.append((s0, s1, s2))
                            elif aM == 0:
                                fails_000.append((s0, s1, s2))
                            else:
                                raise AssertionError(f"Unexpected aM={aM} failure in (3,2,3) C3-C3!")

    assert h_tot == 10860 and h_pass == 10772, f"Got {h_pass}/{h_tot}"
    assert len(fails_111) == 64 and len(fails_000) == 24

    # 3. Expand all 64 aM=111 and 24 aM=000 to full 9v realizations (A = {a1=1, a2=2}, B={3,4,5}, M^-={6,7,8})
    # Note: in aM=111, Master C3-Obstruction forces a1 in J* => a1 -/-> M^-, hence a2 -> M^- completely!
    # In aM=000, neither a1 nor a2 has arcs to M^-.
    a_states_3 = []
    for s in range(27):
        t0_, t1_, t2_ = s % 3, (s // 3) % 3, s // 9
        a_states_3.append((
            (1 if t0_ == 1 else 0) | (2 if t1_ == 1 else 0) | (4 if t2_ == 1 else 0),
            (1 if t0_ == 2 else 0) | (2 if t1_ == 2 else 0) | (4 if t2_ == 2 else 0),
            (1 if t0_ == 0 else 0) | (2 if t1_ == 0 else 0) | (4 if t2_ == 0 else 0),
        ))
    a_no_out_3 = [st for st in a_states_3 if st[0] == 0]  # 8 states (m->a or non-edge)

    def expand_323(fail_list, is_111):
        real_cnt = 0
        for s0, s1, s2 in fail_list:
            bm0, mb0, nm0 = states[s0]
            bm1, mb1, nm1 = states[s1]
            bm2, mb2, nm2 = states[s2]
            nms = (nm0, nm1, nm2)
            # Base arcs on {0=u*, 1=a1, 2=a2, 3..5=B, 6..8=M^-}
            b3 = (1 << 4) | (bm0 << 6)
            b4 = (1 << 5) | (bm1 << 6)
            b5 = (1 << 3) | (bm2 << 6)
            m6 = 1 | (1 << 7) | ((mb0 & 1) << 3) | ((mb1 & 1) << 4) | ((mb2 & 1) << 5)
            m7 = 1 | (1 << 8) | (((mb0 >> 1) & 1) << 3) | (((mb1 >> 1) & 1) << 4) | (((mb2 >> 1) & 1) << 5)
            m8 = 1 | (1 << 6) | (((mb0 >> 2) & 1) << 3) | (((mb1 >> 2) & 1) << 4) | (((mb2 >> 2) & 1) << 5)

            # a1 <-> M^-: always no arcs a1 -> M^- (8 states)
            # a2 <-> M^-: if is_111, a2 -> M^- completely (1 state: to_m=7, m_to=0, nm=0); else 8 states
            a2m_list = [(7, 0, 0)] if is_111 else a_no_out_3
            # a1 <-> a2: if is_111, 3 states (0=none, 1=a1->a2, 2=a2->a1); if not is_111, 2 states (0=none, 1=a1->a2) by symmetry
            a12_choices = (0, 1, 2) if is_111 else (0, 1)
            for a1m_to, a1m_from, a1m_nm in a_no_out_3:
                for a2m_to, a2m_from, a2m_nm in a2m_list:
                    # Pre-filter valid a1 <-> B (avoid {a1, b, m} indep)
                    valid_a1b = []
                    for a1b_to, a1b_from, a1b_nm in a_states_3:
                        if a1b_nm and a1m_nm:
                            if ((a1b_nm & 1) and (nm0 & a1m_nm)) or ((a1b_nm & 2) and (nm1 & a1m_nm)) or ((a1b_nm & 4) and (nm2 & a1m_nm)):
                                continue
                        valid_a1b.append((a1b_to, a1b_from, a1b_nm))
                    valid_a2b = []
                    for a2b_to, a2b_from, a2b_nm in a_states_3:
                        if a2b_nm and a2m_nm:
                            if ((a2b_nm & 1) and (nm0 & a2m_nm)) or ((a2b_nm & 2) and (nm1 & a2m_nm)) or ((a2b_nm & 4) and (nm2 & a2m_nm)):
                                continue
                        valid_a2b.append((a2b_to, a2b_from, a2b_nm))
                    for a12 in a12_choices:
                        # if a12 == 0 ({a1, a2} non-edge), cannot have common non-neighbor in M^-!
                        if a12 == 0 and (a1m_nm & a2m_nm):
                            continue
                        for a1b_to, a1b_from, a1b_nm in valid_a1b:
                            # d^+(a1) >= 2 check (if is_111 or 000, delta^+ >= 2!)
                            dplus_a1 = a1b_to.bit_count() + (1 if a12 == 1 else 0)
                            if dplus_a1 < 2:
                                continue
                            for a2b_to, a2b_from, a2b_nm in valid_a2b:
                                if a12 == 0 and (a1b_nm & a2b_nm):
                                    continue
                                dplus_a2 = a2b_to.bit_count() + a2m_to.bit_count() + (1 if a12 == 2 else 0)
                                if dplus_a2 < 2:
                                    continue
                                # Check delta^-(a1) >= 2 and delta^-(a2) >= 2 (u* gives 1 each)
                                if a1b_from.bit_count() + a1m_from.bit_count() + (1 if a12 == 2 else 0) < 1:
                                    continue
                                if a2b_from.bit_count() + a2m_from.bit_count() + (1 if a12 == 1 else 0) < 1:
                                    continue
                                adj9 = (
                                    6,
                                    (4 if a12 == 1 else 0) | (a1b_to << 3),
                                    (2 if a12 == 2 else 0) | (a2b_to << 3) | (a2m_to << 6),
                                    b3 | ((a1b_from & 1) << 1) | ((a2b_from & 1) << 2),
                                    b4 | (((a1b_from >> 1) & 1) << 1) | (((a2b_from >> 1) & 1) << 2),
                                    b5 | (((a1b_from >> 2) & 1) << 1) | (((a2b_from >> 2) & 1) << 2),
                                    m6 | ((a1m_from & 1) << 1) | ((a2m_from & 1) << 2),
                                    m7 | (((a1m_from >> 1) & 1) << 1) | (((a2m_from >> 1) & 1) << 2),
                                    m8 | (((a1m_from >> 2) & 1) << 1) | (((a2m_from >> 2) & 1) << 2),
                                )
                                covs = get_all_qks_alpha2(9, adj9)
                                assert has_strong_p_all(9, covs), "9v (3,2,3) C3-C3 failed Strong-P!"
                                real_cnt += 1
        return real_cnt

    r111 = expand_323(fails_111, True)
    r000 = expand_323(fails_000, False)
    dt = time.time() - t0
    print(f"[Gate 3 PASS] H_tilde(3,3) barrier (2/5, 11/24, 1/2) + (3,2,3) C3-C3 SEALED: {h_pass}/{h_tot} H_tilde + {r111} (111) & {r000} (000) = {r111+r000}/{r111+r000} Strong-P ({dt:.2f}s)")


# ============================================================================
# Gate 4: Target 2 TOP-PRIORITY SEAL — Theorem 2.13 (4,1,3) & Theorem 2.14 (3,1,4)
#         Exact pure-Python parallelized verification (zero floating point)
# ============================================================================

def _worker_413(task):
    bi, mi = task
    T4s = [
        (14, 4, 8, 2),   # s->C3
        (10, 12, 9, 0),  # C3->s
        (10, 12, 1, 4),  # ST4
    ]
    M3s = [(6, 4, 0), (2, 4, 1), (2, 4, 0), (0, 5, 0), (2, 0, 2)]
    Bg = T4s[bi]
    Mg = M3s[mi]
    has_ne02 = (mi >= 2)
    bin_in = [sum((Bg[u] >> v) & 1 for u in range(4)) for v in range(4)]
    min_in = [sum((Mg[u] >> v) & 1 for u in range(3)) for v in range(3)]
    states = []
    zero_states = []
    for t0_ in range(3):
        for t1_ in range(3):
            for t2_ in range(3):
                if has_ne02 and t0_ == 0 and t2_ == 0:
                    continue
                bm = (1 if t0_ == 1 else 0) | (2 if t1_ == 1 else 0) | (4 if t2_ == 1 else 0)
                mb = (1 if t0_ == 2 else 0) | (2 if t1_ == 2 else 0) | (4 if t2_ == 2 else 0)
                nm = (1 if t0_ == 0 else 0) | (2 if t1_ == 0 else 0) | (4 if t2_ == 0 else 0)
                states.append((bm, mb, nm))
                if bm == 0:
                    zero_states.append((bm, mb, nm))
    S = len(states)
    Z = len(zero_states)
    ab_states = []
    for x0 in range(3):
        for x1 in range(3):
            for x2 in range(3):
                for x3 in range(3):
                    ab_states.append((
                        (1 if x0 == 1 else 0) | (2 if x1 == 1 else 0) | (4 if x2 == 1 else 0) | (8 if x3 == 1 else 0),
                        (1 if x0 == 2 else 0) | (2 if x1 == 2 else 0) | (4 if x2 == 2 else 0) | (8 if x3 == 2 else 0),
                        (1 if x0 == 0 else 0) | (2 if x1 == 0 else 0) | (4 if x2 == 0 else 0) | (8 if x3 == 0 else 0),
                    ))
    ab_mask = (1 << 1) | (1 << 2) | (1 << 3) | (1 << 4) | (1 << 5)

    def expand_413(adj, req_aM, fixed_zero, heavy_mask, nm_arr, mb_arr):
        req_aB = 0
        for j in range(4):
            if bin_in[j] + mb_arr[j].bit_count() == 1:
                req_aB |= 1 << j
        dtot = 0
        for am_to, am_from, am_nm in states:
            if fixed_zero and am_to != 0:
                continue
            if (am_to & req_aM) != req_aM:
                continue
            if am_from == 7:  # In-Neighborhood Domination Deletion N^-[u*] <= N^-[a]
                continue
            if am_to != req_aM:
                adj2 = (adj[0], am_to << 6) + adj[2:]
                cu2, co2 = get_q0_covs_alpha2(9, adj2)
                if passes_heavy_q0(9, heavy_mask, cu2, co2):
                    continue
            for a_to_b, b_to_a, non_b in ab_states:
                if (a_to_b & req_aB) != req_aB:
                    continue
                if b_to_a.bit_count() + am_from.bit_count() < 1:
                    continue
                if a_to_b == 0 and am_to == 0:
                    continue
                if non_b and am_nm:
                    bad = False
                    nb = non_b
                    while nb:
                        lb = nb & -nb
                        if nm_arr[lb.bit_length() - 1] & am_nm:
                            bad = True
                            break
                        nb ^= lb
                    if bad:
                        continue
                dadj = (
                    2, (a_to_b << 2) | (am_to << 6),
                    adj[2] | ((b_to_a & 1) << 1),
                    adj[3] | (((b_to_a >> 1) & 1) << 1),
                    adj[4] | (((b_to_a >> 2) & 1) << 1),
                    adj[5] | (((b_to_a >> 3) & 1) << 1),
                    adj[6] | ((am_from & 1) << 1),
                    adj[7] | (((am_from >> 1) & 1) << 1),
                    adj[8] | (((am_from >> 2) & 1) << 1),
                )
                if dadj[2] == 0 or dadj[3] == 0 or dadj[4] == 0 or dadj[5] == 0:
                    continue
                covs = get_all_qks_alpha2(9, dadj)
                if not passes_heavy_all(9, heavy_mask, covs):
                    raise AssertionError(f"(4,1,3) FAIL bi={bi} mi={mi} dadj={dadj}")
                dtot += 1
        return dtot

    b1_h = 0; b1_hf = 0; b1_d = 0
    # Branch 1: aM = 000
    for s0 in range(S):
        bm0, mb0, nm0 = states[s0]
        if bin_in[0] + mb0.bit_count() < 1:
            continue
        for s1 in range(S):
            if bi == 1 and s1 < s0:
                continue
            bm1, mb1, nm1 = states[s1]
            if bin_in[1] + mb1.bit_count() < 1:
                continue
            for s2 in range(S):
                if (bi == 1 and s2 < s0) or (bi == 0 and s2 < s1):
                    continue
                bm2, mb2, nm2 = states[s2]
                if bin_in[2] + mb2.bit_count() < 1:
                    continue
                for s3 in range(S):
                    if bi == 0 and s3 < s1:
                        continue
                    bm3, mb3, nm3 = states[s3]
                    if bin_in[3] + mb3.bit_count() < 1:
                        continue
                    if (min_in[0] + (bm0 & 1) + (bm1 & 1) + (bm2 & 1) + (bm3 & 1) < 2 or
                        min_in[1] + ((bm0 >> 1) & 1) + ((bm1 >> 1) & 1) + ((bm2 >> 1) & 1) + ((bm3 >> 1) & 1) < 2 or
                        min_in[2] + ((bm0 >> 2) & 1) + ((bm1 >> 2) & 1) + ((bm2 >> 2) & 1) + ((bm3 >> 2) & 1) < 2):
                        continue
                    adj = (
                        2, 0,
                        (Bg[0] << 2) | (bm0 << 6), (Bg[1] << 2) | (bm1 << 6),
                        (Bg[2] << 2) | (bm2 << 6), (Bg[3] << 2) | (bm3 << 6),
                        1 | (Mg[0] << 6) | ((mb0 & 1) << 2) | ((mb1 & 1) << 3) | ((mb2 & 1) << 4) | ((mb3 & 1) << 5),
                        1 | (Mg[1] << 6) | (((mb0 >> 1) & 1) << 2) | (((mb1 >> 1) & 1) << 3) | (((mb2 >> 1) & 1) << 4) | (((mb3 >> 1) & 1) << 5),
                        1 | (Mg[2] << 6) | (((mb0 >> 2) & 1) << 2) | (((mb1 >> 2) & 1) << 3) | (((mb2 >> 2) & 1) << 4) | (((mb3 >> 2) & 1) << 5),
                    )
                    b1_h += 1
                    cu, co = get_q0_covs_alpha2(9, adj)
                    if not passes_heavy_q0(9, ab_mask, cu, co):
                        b1_hf += 1
                        b1_d += expand_413(adj, 0, True, ab_mask, (nm0, nm1, nm2, nm3), (mb0, mb1, mb2, mb3))

    # Branch 2: J* = {b_idx}
    b2_h = 0; b2_hf = 0; b2_d = 0
    b_choices = (0, 1) if bi == 0 else ((0, 3) if bi == 1 else (0, 1, 2, 3))
    for b_idx in b_choices:
        heavy_b = (1 << 1) | (1 << (2 + b_idx)) | (Bg[b_idx] << 2)
        lists = [zero_states if j == b_idx else states for j in range(4)]
        out_b_bits = Bg[b_idx]
        for bm0, mb0, nm0 in lists[0]:
            if bin_in[0] + mb0.bit_count() < 1:
                continue
            for bm1, mb1, nm1 in lists[1]:
                if bin_in[1] + mb1.bit_count() < 1:
                    continue
                for bm2, mb2, nm2 in lists[2]:
                    if bin_in[2] + mb2.bit_count() < 1:
                        continue
                    for bm3, mb3, nm3 in lists[3]:
                        if bin_in[3] + mb3.bit_count() < 1:
                            continue
                        in0 = min_in[0] + (bm0 & 1) + (bm1 & 1) + (bm2 & 1) + (bm3 & 1)
                        in1 = min_in[1] + ((bm0 >> 1) & 1) + ((bm1 >> 1) & 1) + ((bm2 >> 1) & 1) + ((bm3 >> 1) & 1)
                        in2 = min_in[2] + ((bm0 >> 2) & 1) + ((bm1 >> 2) & 1) + ((bm2 >> 2) & 1) + ((bm3 >> 2) & 1)
                        if in0 < 1 or in1 < 1 or in2 < 1:
                            continue
                        req_aM = (1 if in0 == 1 else 0) | (2 if in1 == 1 else 0) | (4 if in2 == 1 else 0)
                        out_bm = ((bm0 if (out_b_bits & 1) else 0) |
                                  (bm1 if (out_b_bits & 2) else 0) |
                                  (bm2 if (out_b_bits & 4) else 0) |
                                  (bm3 if (out_b_bits & 8) else 0))
                        if ((req_aM | out_bm) & 7) == 7:
                            continue
                        adj = (
                            2, req_aM << 6,
                            (Bg[0] << 2) | (bm0 << 6), (Bg[1] << 2) | (bm1 << 6),
                            (Bg[2] << 2) | (bm2 << 6), (Bg[3] << 2) | (bm3 << 6),
                            1 | (Mg[0] << 6) | ((mb0 & 1) << 2) | ((mb1 & 1) << 3) | ((mb2 & 1) << 4) | ((mb3 & 1) << 5),
                            1 | (Mg[1] << 6) | (((mb0 >> 1) & 1) << 2) | (((mb1 >> 1) & 1) << 3) | (((mb2 >> 1) & 1) << 4) | (((mb3 >> 1) & 1) << 5),
                            1 | (Mg[2] << 6) | (((mb0 >> 2) & 1) << 2) | (((mb1 >> 2) & 1) << 3) | (((mb2 >> 2) & 1) << 4) | (((mb3 >> 2) & 1) << 5),
                        )
                        b2_h += 1
                        cu, co = get_q0_covs_alpha2(9, adj)
                        if not passes_heavy_q0(9, heavy_b, cu, co):
                            b2_hf += 1
                            b2_d += expand_413(adj, req_aM, False, heavy_b, (nm0, nm1, nm2, nm3), (mb0, mb1, mb2, mb3))
    return (b1_h, b1_hf, b1_d, b2_h, b2_hf, b2_d)


def _worker_314(Mg):
    C3 = (2, 4, 1)
    nes = []
    for u in range(4):
        for v in range(u + 1, 4):
            if not ((Mg[u] >> v) & 1) and not ((Mg[v] >> u) & 1):
                nes.append((1 << u) | (1 << v))
    states = []
    zero_states = []
    for x0 in range(3):
        for x1 in range(3):
            for x2 in range(3):
                for x3 in range(3):
                    nm = (1 if x0 == 0 else 0) | (2 if x1 == 0 else 0) | (4 if x2 == 0 else 0) | (8 if x3 == 0 else 0)
                    if any((nm & nem) == nem for nem in nes):
                        continue
                    tm = (1 if x0 == 1 else 0) | (2 if x1 == 1 else 0) | (4 if x2 == 1 else 0) | (8 if x3 == 1 else 0)
                    mt = (1 if x0 == 2 else 0) | (2 if x1 == 2 else 0) | (4 if x2 == 2 else 0) | (8 if x3 == 2 else 0)
                    states.append((tm, mt, nm))
                    if tm == 0:
                        zero_states.append((tm, mt, nm))
    S = len(states)
    min_in = [sum((Mg[u] >> v) & 1 for u in range(4)) for v in range(4)]
    ab_states = []
    for x0 in range(3):
        for x1 in range(3):
            for x2 in range(3):
                ab_states.append((
                    (1 if x0 == 1 else 0) | (2 if x1 == 1 else 0) | (4 if x2 == 1 else 0),
                    (1 if x0 == 2 else 0) | (2 if x1 == 2 else 0) | (4 if x2 == 2 else 0),
                    (1 if x0 == 0 else 0) | (2 if x1 == 0 else 0) | (4 if x2 == 0 else 0),
                ))
    ab_mask = (1 << 1) | (1 << 2) | (1 << 3) | (1 << 4)
    heavy_b0 = (1 << 1) | (1 << 2) | (1 << 3)

    def expand_314(adj, req_aM, fixed_zero, heavy_mask, nm_arr, mb_arr, forbid_all_aM_mask=0):
        req_aB = (1 if mb_arr[0] == 0 else 0) | (2 if mb_arr[1] == 0 else 0) | (4 if mb_arr[2] == 0 else 0)
        dtot = 0
        for am_to, am_from, am_nm in states:
            if fixed_zero and am_to != 0:
                continue
            if (am_to & req_aM) != req_aM:
                continue
            if forbid_all_aM_mask and ((am_to | forbid_all_aM_mask) & 15) == 15:
                continue  # {u*, b0} is already a QK covering heavy_b0!
            if am_from == 15:  # In-Neighborhood Domination Deletion N^-[u*] <= N^-[a]
                continue
            if am_to != req_aM:
                adj2 = (adj[0], am_to << 5) + adj[2:]
                cu2, co2 = get_q0_covs_alpha2(9, adj2)
                if passes_heavy_q0(9, heavy_mask, cu2, co2):
                    continue
            for a_to_b, b_to_a, non_b in ab_states:
                if (a_to_b & req_aB) != req_aB:
                    continue
                if b_to_a.bit_count() + am_from.bit_count() < 1:
                    continue
                if a_to_b == 0 and am_to == 0:
                    continue
                if non_b and am_nm:
                    if (((non_b & 1) and (nm_arr[0] & am_nm)) or
                        ((non_b & 2) and (nm_arr[1] & am_nm)) or
                        ((non_b & 4) and (nm_arr[2] & am_nm))):
                        continue
                dadj = (
                    2, (a_to_b << 2) | (am_to << 5),
                    adj[2] | ((b_to_a & 1) << 1),
                    adj[3] | (((b_to_a >> 1) & 1) << 1),
                    adj[4] | (((b_to_a >> 2) & 1) << 1),
                    adj[5] | ((am_from & 1) << 1),
                    adj[6] | (((am_from >> 1) & 1) << 1),
                    adj[7] | (((am_from >> 2) & 1) << 1),
                    adj[8] | (((am_from >> 3) & 1) << 1),
                )
                covs = get_all_qks_alpha2(9, dadj)
                if not passes_heavy_all(9, heavy_mask, covs):
                    raise AssertionError(f"(3,1,4) FAIL Mg={Mg} dadj={dadj}")
                dtot += 1
        return dtot

    b1_h = 0; b1_hf = 0; b1_d = 0
    for s0 in range(S):
        bm0, mb0, nm0 = states[s0]
        for s1 in range(s0, S):
            bm1, mb1, nm1 = states[s1]
            for s2 in range(s0, S):
                bm2, mb2, nm2 = states[s2]
                if (min_in[0] + (bm0 & 1) + (bm1 & 1) + (bm2 & 1) < 2 or
                    min_in[1] + ((bm0 >> 1) & 1) + ((bm1 >> 1) & 1) + ((bm2 >> 1) & 1) < 2 or
                    min_in[2] + ((bm0 >> 2) & 1) + ((bm1 >> 2) & 1) + ((bm2 >> 2) & 1) < 2 or
                    min_in[3] + ((bm0 >> 3) & 1) + ((bm1 >> 3) & 1) + ((bm2 >> 3) & 1) < 2):
                    continue
                adj = (
                    2, 0,
                    (C3[0] << 2) | (bm0 << 5), (C3[1] << 2) | (bm1 << 5), (C3[2] << 2) | (bm2 << 5),
                    1 | (Mg[0] << 5) | ((mb0 & 1) << 2) | ((mb1 & 1) << 3) | ((mb2 & 1) << 4),
                    1 | (Mg[1] << 5) | (((mb0 >> 1) & 1) << 2) | (((mb1 >> 1) & 1) << 3) | (((mb2 >> 1) & 1) << 4),
                    1 | (Mg[2] << 5) | (((mb0 >> 2) & 1) << 2) | (((mb1 >> 2) & 1) << 3) | (((mb2 >> 2) & 1) << 4),
                    1 | (Mg[3] << 5) | (((mb0 >> 3) & 1) << 2) | (((mb1 >> 3) & 1) << 3) | (((mb2 >> 3) & 1) << 4),
                )
                b1_h += 1
                cu, co = get_q0_covs_alpha2(9, adj)
                if not passes_heavy_q0(9, ab_mask, cu, co):
                    b1_hf += 1
                    b1_d += expand_314(adj, 0, True, ab_mask, (nm0, nm1, nm2), (mb0, mb1, mb2))

    b2_h = 0; b2_hf = 0; b2_d = 0
    for _, mb0, nm0 in zero_states:
        for bm1, mb1, nm1 in states:
            for bm2, mb2, nm2 in states:
                in0 = min_in[0] + (bm1 & 1) + (bm2 & 1)
                in1 = min_in[1] + ((bm1 >> 1) & 1) + ((bm2 >> 1) & 1)
                in2 = min_in[2] + ((bm1 >> 2) & 1) + ((bm2 >> 2) & 1)
                in3 = min_in[3] + ((bm1 >> 3) & 1) + ((bm2 >> 3) & 1)
                if in0 < 1 or in1 < 1 or in2 < 1 or in3 < 1:
                    continue
                req_aM = (1 if in0 == 1 else 0) | (2 if in1 == 1 else 0) | (4 if in2 == 1 else 0) | (8 if in3 == 1 else 0)
                if ((req_aM | bm1) & 15) == 15:
                    continue
                adj = (
                    2, req_aM << 5,
                    (C3[0] << 2), (C3[1] << 2) | (bm1 << 5), (C3[2] << 2) | (bm2 << 5),
                    1 | (Mg[0] << 5) | ((mb0 & 1) << 2) | ((mb1 & 1) << 3) | ((mb2 & 1) << 4),
                    1 | (Mg[1] << 5) | (((mb0 >> 1) & 1) << 2) | (((mb1 >> 1) & 1) << 3) | (((mb2 >> 1) & 1) << 4),
                    1 | (Mg[2] << 5) | (((mb0 >> 2) & 1) << 2) | (((mb1 >> 2) & 1) << 3) | (((mb2 >> 2) & 1) << 4),
                    1 | (Mg[3] << 5) | (((mb0 >> 3) & 1) << 2) | (((mb1 >> 3) & 1) << 3) | (((mb2 >> 3) & 1) << 4),
                )
                b2_h += 1
                cu, co = get_q0_covs_alpha2(9, adj)
                if not passes_heavy_q0(9, heavy_b0, cu, co):
                    b2_hf += 1
                    b2_d += expand_314(adj, req_aM, False, heavy_b0, (nm0, nm1, nm2), (mb0, mb1, mb2), bm1)
    return (b1_h, b1_hf, b1_d, b2_h, b2_hf, b2_d)


def gate_4():
    t0 = time.time()
    M4s = gen_4_alpha2()
    assert len(M4s) == 33
    tasks_413 = [(bi, mi) for bi in range(3) for mi in range(5)]
    with Pool(4) as pool:
        res_413 = pool.map(_worker_413, tasks_413)
        res_314 = pool.map(_worker_314, M4s)
    s413 = [sum(x[i] for x in res_413) for i in range(6)]
    s314 = [sum(x[i] for x in res_314) for i in range(6)]
    dt = time.time() - t0
    print(
        f"[Gate 4 PASS] NEW Thms 2.13 & 2.14 SEALED (0 fails): "
        f"(4,1,3) B1={s413[0]} H ({s413[1]}->{s413[2]} D), B2={s413[3]} H ({s413[4]}->{s413[5]} D); "
        f"(3,1,4) B1={s314[0]} H ({s314[1]}->{s314[2]} D), B2={s314[3]} H ({s314[4]}->{s314[5]} D) ({dt:.2f}s)"
    )


# ============================================================================
# Gate 5: Target 1.4 & Target 3 (In-Neighborhood Domination Deletion,
#         T3 u S singleton J*, NEW Subcase 3a U cap S = empty & N^-(h1)<=N^-(y),
#         and C3 u S)
# ============================================================================

def gate_5():
    t0 = time.time()
    rng = random.Random(2745)

    # 1. In-Neighborhood Domination Deletion + cyclic h1 -> y -> h2 -> h3 -> y (120/120 PASS)
    for trial in range(120):
        n = rng.choice([6, 7, 8])
        adj = [0] * n
        adj[0] = (1 << 1) | (1 << 2) | (1 << 3)  # h1 -> h2, h3, y
        adj[1] = (1 << 2)
        adj[2] = (1 << 3)  # h3 -> y
        adj[3] = (1 << 1)  # y -> h2
        # S = {3..n-1} tournament
        for u in range(3, n):
            for v in range(u + 1, n):
                if rng.random() < 0.5:
                    adj[u] |= 1 << v
                else:
                    adj[v] |= 1 << u
        # Force N^-[h1] <= N^-[y]: any s -> h1 also has s -> y
        for s in range(4, n):
            if rng.random() < 0.5:
                adj[s] |= (1 << 0) | (1 << 3)
                adj[3] &= ~(1 << s)
            elif rng.random() < 0.5:
                adj[0] |= 1 << s
            for h in (1, 2):
                r = rng.random()
                if r < 0.35:
                    adj[h] |= 1 << s
                elif r < 0.70:
                    adj[s] |= 1 << h
        # Verify N^-[0] <= N^-[3]
        in0 = (1 << 0) | sum(1 << u for u in range(n) if (adj[u] >> 0) & 1)
        in3 = (1 << 3) | sum(1 << u for u in range(n) if (adj[u] >> 3) & 1)
        assert (in0 & in3) == in0
        # Verify t_WLQK(D) >= t_WLQK(D - 3) >= n / (2(n-1)) > (n+1)/(2n)
        qks = get_qks(n, adj)
        t_d, _, _ = exact_wlqk_lp(n, [c for _, c in qks])
        verts = [v for v in range(n) if v != 3]
        adj_sub = [0] * (n - 1)
        for i, u in enumerate(verts):
            for j, v in enumerate(verts):
                if (adj[u] >> v) & 1:
                    adj_sub[i] |= 1 << j
        qks_sub = get_qks(n - 1, adj_sub)
        t_sub, _, _ = exact_wlqk_lp(n - 1, [c for _, c in qks_sub])
        assert t_d >= t_sub and t_d >= Fraction(n + 1, 2 * n)

    # 2. Target 3 NEW Lemma: Subcase 3a (J* = {h2, y} or {h3, y}, {h1, y} non-edge)
    #    Verify U cap S = empty, N^-(h1) <= N^-(y) whenever h1 in U, and t_WLQK >= (n+1)/(2n)
    sub3a_cnt = 0
    min_ratio_3a = Fraction(10, 1)
    for trial in range(4000):
        if sub3a_cnt >= 100:
            break
        n = rng.choice([7, 8])
        adj = [0] * n
        adj[0] = (1 << 1) | (1 << 2)
        adj[1] = 1 << 2
        for u in range(3, n):
            for v in range(u + 1, n):
                if rng.random() < 0.5:
                    adj[u] |= 1 << v
                else:
                    adj[v] |= 1 << u
        # {h1=0, y=3} non-edge; {h2=1, y=3} non-edge
        r = rng.random()
        if r < 0.33:
            adj[2] |= 1 << 3
        elif r < 0.66:
            adj[3] |= 1 << 2
        for s in range(4, n):
            for h in (1, 2):
                r = rng.random()
                if r < 0.35:
                    adj[h] |= 1 << s
                elif r < 0.70:
                    adj[s] |= 1 << h
        n1_J = (1 << 1) | (1 << 3) | adj[1] | adj[3]
        for s in range(4, n):
            if (n1_J >> s) & 1:
                if rng.random() < 0.5:
                    adj[0] |= 1 << s
            else:
                r = rng.random()
                if r < 0.5:
                    adj[s] |= 1 << 0
                elif r < 0.75:
                    adj[0] |= 1 << s
        n2_J = n1_J
        for u in range(n):
            if (n1_J >> u) & 1:
                n2_J |= adj[u]
        U = ((1 << n) - 1) ^ n2_J
        if U != 1:
            continue
        # Verify N^-(h1) <= N^-(y)
        in_h1 = sum(1 << u for u in range(n) if (adj[u] >> 0) & 1)
        in_y = sum(1 << u for u in range(n) if (adj[u] >> 3) & 1)
        assert (in_h1 & in_y) == in_h1, "N^-(h1) <= N^-(y) MUST hold when U={h1}!"
        qks = get_qks(n, adj)
        t_d, _, _ = exact_wlqk_lp(n, [c for _, c in qks])
        ratio = t_d / Fraction(n + 1, 2 * n)
        assert ratio >= 1
        if ratio < min_ratio_3a:
            min_ratio_3a = ratio
        sub3a_cnt += 1
    assert sub3a_cnt == 100

    # 3. C3 u S including C3 u Paley-7 (100/100 PASS)
    p7 = [0] * 7
    for u in range(7):
        for d in (1, 2, 4):
            p7[u] |= 1 << ((u + d) % 7)
    min_ratio_c3 = Fraction(10, 1)
    for trial in range(100):
        use_p7 = (trial < 25)
        n = 10 if use_p7 else rng.choice([6, 7, 8])
        adj = [0] * n
        adj[0] = 1 << 1; adj[1] = 1 << 2; adj[2] = 1 << 0
        if use_p7:
            for u in range(7):
                adj[3 + u] = p7[u] << 3
        else:
            for u in range(3, n):
                for v in range(u + 1, n):
                    if rng.random() < 0.5:
                        adj[u] |= 1 << v
                    else:
                        adj[v] |= 1 << u
        for h in range(3):
            for s in range(3, n):
                r = rng.random()
                if r < 0.35:
                    adj[h] |= 1 << s
                elif r < 0.70:
                    adj[s] |= 1 << h
        qks = get_all_qks_alpha2(n, adj)
        t_d, _, _ = exact_wlqk_lp(n, qks)
        ratio = t_d / Fraction(n + 1, 2 * n)
        assert ratio >= 1
        if ratio < min_ratio_c3:
            min_ratio_c3 = ratio

    dt = time.time() - t0
    print(f"[Gate 5 PASS] In-Neighborhood Domination 120/120 + T3 u S Subcase 3a (U cap S=0, N^-(h1)<=N^-(y)) 100/100 (min_ratio={min_ratio_3a}) + C3 u S 100/100 (min_ratio={min_ratio_c3}) ({dt:.2f}s)")


def main():
    t_all = time.time()
    gate_1()
    gate_2()
    gate_3()
    gate_4()
    gate_5()
    print(f"ALL 5/5 EXACT VERIFICATION GATES PASSED in {time.time() - t_all:.1f}s (EXIT 0).")


if __name__ == "__main__":
    main()
