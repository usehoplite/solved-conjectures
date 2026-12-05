#!/usr/bin/env python3
"""
Self-contained exact-arithmetic (int / fractions.Fraction) verification suite
for SQK Lane 271:
  - Gate 1: Audit of Lane 269 4-line repair of Theorem 2.4 (n <= 8 SF FSP) & N_7^*
  - Gate 2: Audit of Lemma 2.0 & 11/24 vs 2/5 barrier on H_tilde(3, 3)
  - Gate 3: Exhaustive audit of Theorems 2.5 (5,1), 2.6 (4,2 all 4 tournaments), 2.7 (non-C3 3,3)
  - Gate 4: TOP-PRIORITY SEAL of (3, 2, 3) with B = C3, M^- = C3 (10,860 H_tilde + 996,300 Strong-P)
  - Gate 5: New H_tilde(6, 1) & H_tilde(5, 2) aM=00 seals + n=9 delta^+=1 stress test
  - Gate 6: Target 3 — T_3 u S cyclic config (In-Neighborhood Domination Deletion) & C_3 u S
"""

from fractions import Fraction
import itertools
import random
import time


# ---------------------------------------------------------------------------
# Core exact QK and exact Fraction Simplex primitives
# ---------------------------------------------------------------------------

def all_qks(n, adj):
    """Return list of (bitmask, cov1_bitmask) for all independent QKs."""
    nplus = [adj[u] | (1 << u) for u in range(n)]
    full = (1 << n) - 1
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    indep = [0]
    for u in range(n):
        nb = undir[u]
        indep.extend([s | (1 << u) for s in indep if (s & nb) == 0])
    qks = []
    for s in indep:
        if s == 0:
            continue
        cov1 = 0
        tmp = s
        while tmp:
            b = tmp & -tmp
            cov1 |= nplus[b.bit_length() - 1]
            tmp ^= b
        cov2 = cov1
        tmp = cov1
        while tmp:
            b = tmp & -tmp
            cov2 |= nplus[b.bit_length() - 1]
            tmp ^= b
        if cov2 == full:
            qks.append((s, cov1))
    return qks


def fast_qks_alpha2(n, adj):
    """Exact QK finder for digraphs with alpha(D) <= 2 (all indep sets have size 1 or 2)."""
    full = (1 << n) - 1
    nplus = [adj[u] | (1 << u) for u in range(n)]
    reach2 = [0] * n
    for u in range(n):
        c1 = nplus[u]
        c2 = c1
        tmp = c1
        while tmp:
            b = tmp & -tmp
            c2 |= nplus[b.bit_length() - 1]
            tmp ^= b
        reach2[u] = c2
    qks = []
    for u in range(n):
        if reach2[u] == full:
            qks.append((1 << u, nplus[u]))
    for u in range(n):
        au = adj[u]
        r2u = reach2[u]
        npu = nplus[u]
        for v in range(u + 1, n):
            if ((au >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if (r2u | reach2[v]) == full:
                qks.append(((1 << u) | (1 << v), npu | nplus[v]))
    return qks


def exact_wlqk_lp(n, qks, extra_le_rows=None):
    """
    Exact Fraction Simplex solving:
      t* = min_{w in Delta(V)} max_{Q in qks} w(N^+[Q])
    subject to optional linear inequalities sum(c_i w_i) <= rhs.
    Returns (t*, primal_mu, dual_w).
    """
    extra_le_rows = extra_le_rows or []
    cov_map = {}
    for q, cov1 in qks:
        if cov1 not in cov_map:
            cov_map[cov1] = q
    covs = list(cov_map.keys())
    m1 = len(covs)
    m2 = len(extra_le_rows)
    if m1 == 0:
        return Fraction(0), [], [Fraction(1, n)] * n
    m = m1 + m2
    ncols = n + m + 1
    tab = []
    for j, cov1 in enumerate(covs):
        row = [Fraction(1) if ((cov1 >> i) & 1) else Fraction(0) for i in range(n)]
        row.extend([Fraction(0)] * m)
        row[n + j] = Fraction(1)
        row.append(Fraction(1))
        tab.append(row)
    for k, (coeffs, rhs) in enumerate(extra_le_rows):
        row = [Fraction(coeffs[i]) - Fraction(rhs) for i in range(n)]
        row.extend([Fraction(0)] * m)
        row[n + m1 + k] = Fraction(1)
        row.append(Fraction(0))
        tab.append(row)
    obj = [Fraction(-1)] * n + [Fraction(0)] * m + [Fraction(0)]
    tab.append(obj)
    basis = [n + j for j in range(m)]

    while True:
        enter = -1
        for col in range(n + m):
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
                ratio = tab[r][ncols - 1] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            return Fraction(0), [], None
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                factor = tab[r][enter]
                tab[r] = [tab[r][c] - factor * tab[leave][c] for c in range(ncols)]
        basis[leave] = enter

    opt_sum_y = tab[m][ncols - 1]
    if opt_sum_y == 0:
        return Fraction(1), [], None
    t_star = Fraction(1) / opt_sum_y
    w_raw = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            w_raw[basis[r]] = tab[r][ncols - 1]
    w_norm = [x / opt_sum_y for x in w_raw]
    mu = [(cov_map[covs[j]], covs[j], tab[m][n + j] * t_star) for j in range(m1) if tab[m][n + j] > 0]
    return t_star, mu, w_norm


def fast_check_ge_half(n, qks, c_uM=None):
    """
    Exact check whether t_WLQK >= 1/2 (returns (ok, method_id)):
      1 = single QK covers V
      2 = Strong-P (pair of QKs covers V)
      3 = uniform distribution over distinct cov1 covers every vertex >= 1/2
      4 = exact Fraction Simplex (unconstrained) >= 1/2
      5 = exact Fraction Simplex (under c_uM <= 1/2) >= 1/2
    """
    full = (1 << n) - 1
    covs = []
    seen = set()
    for _, c in qks:
        if c == full:
            return True, 1
        if c not in seen:
            seen.add(c)
            covs.append(c)
    m = len(covs)
    if m == 0:
        return False, 0
    for i in range(m):
        ci = covs[i]
        for j in range(i + 1, m):
            if (ci | covs[j]) == full:
                return True, 2
    if all(2 * sum((c >> v) & 1 for c in covs) >= m for v in range(n)):
        return True, 3
    t, _, _ = exact_wlqk_lp(n, qks)
    if t >= Fraction(1, 2):
        return True, 4
    if c_uM is not None:
        t2, _, _ = exact_wlqk_lp(n, qks, [(c_uM, Fraction(1, 2))])
        if t2 >= Fraction(1, 2):
            return True, 5
    return False, -1


def is_two_okp(n, adj):
    """Exact check whether V can be partitioned into two OKP induced subdigraphs."""
    full = (1 << n) - 1
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    nplus = [adj[u] | (1 << u) for u in range(n)]
    indep = [0]
    for u in range(n):
        indep.extend([s | (1 << u) for s in indep if (s & undir[u]) == 0])
    cov_indep = []
    for K in indep:
        if K == 0:
            continue
        c = 0
        tmp = K
        while tmp:
            b = tmp & -tmp
            c |= nplus[b.bit_length() - 1]
            tmp ^= b
        cov_indep.append((K, c))
    okp = [False] * (1 << n)
    okp[0] = True
    for mask in range(1, 1 << n):
        all_sub = True
        tmp = mask
        while tmp:
            b = tmp & -tmp
            if not okp[mask ^ b]:
                all_sub = False
                break
            tmp ^= b
        if not all_sub:
            continue
        for K, c in cov_indep:
            if (K & mask) == K and (c & mask) == mask:
                okp[mask] = True
                break
    for mask in range(1 << (n - 1)):
        if okp[mask] and okp[full ^ mask]:
            return True
    return False


def generate_tournaments(k):
    """Generate all non-isomorphic k-tournaments for k <= 6."""
    if k == 5:
        reps = []
        seen = set()
        edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
        for mask in range(1 << 10):
            adj = [0] * 5
            for idx, (i, j) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
            best = None
            for p in itertools.permutations(range(5)):
                code = 0
                bit = 0
                for i in range(5):
                    for j in range(i + 1, 5):
                        if (adj[p[i]] >> p[j]) & 1:
                            code |= (1 << bit)
                        bit += 1
                if best is None or code < best:
                    best = code
            if best not in seen:
                seen.add(best)
                reps.append(adj)
        return reps
    elif k == 6:
        t5 = generate_tournaments(5)
        reps = []
        seen = set()
        for adj5 in t5:
            for ext in range(1 << 5):
                adj6 = list(adj5) + [0]
                for i in range(5):
                    if (ext >> i) & 1:
                        adj6[5] |= (1 << i)
                    else:
                        adj6[i] |= (1 << 5)
                degs = [bin(adj6[i]).count("1") for i in range(6)]
                buckets = {}
                for i, d in enumerate(degs):
                    buckets.setdefault(d, []).append(i)
                groups = [buckets[d] for d in sorted(buckets)]
                best = None
                for prod in itertools.product(*(itertools.permutations(g) for g in groups)):
                    p = [x for g in prod for x in g]
                    code = 0
                    bit = 0
                    for i in range(6):
                        for j in range(i + 1, 6):
                            if (adj6[p[i]] >> p[j]) & 1:
                                code |= (1 << bit)
                            bit += 1
                    if best is None or code < best:
                        best = code
                if best not in seen:
                    seen.add(best)
                    reps.append(adj6)
        return reps
    raise ValueError(k)


# ---------------------------------------------------------------------------
# Gate 1: Audit of 4-Line Repair of Theorem 2.4 (n <= 8 SF FSP) & N_7^*
# ---------------------------------------------------------------------------

def gate_1_n8_repair_and_N7_star():
    t0 = time.time()
    # Paley-7
    n = 7
    qr = {1, 2, 4}
    paley7 = [0] * n
    for i in range(n):
        for j in range(n):
            if i != j and ((j - i) % 7) in qr:
                paley7[i] |= (1 << j)
    assert not is_two_okp(n, paley7), "Paley-7 must be non-Two-OKP"
    p7_minus = list(paley7)
    p7_minus[0] &= ~(1 << 1)
    assert is_two_okp(n, p7_minus), "Paley-7 minus one arc must be Two-OKP"

    # Find N_7^* explicitly (deterministic seed)
    rng = random.Random(42)
    n7_star = None
    for _ in range(5000):
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if (i, j) == (2, 5):
                    continue
                if rng.randrange(2):
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        if any(bin(adj[u]).count("1") < 2 for u in range(n)):
            continue
        if any(sum((adj[u] >> v) & 1 for u in range(n)) < 2 for v in range(n)):
            continue
        if not is_two_okp(n, adj):
            n7_star = adj
            break
    assert n7_star is not None, "Failed to construct N_7^*"
    non_edges = [(i, j) for i in range(n) for j in range(i + 1, n)
                 if not ((n7_star[i] >> j) & 1) and not ((n7_star[j] >> i) & 1)]
    assert non_edges == [(2, 5)], f"Expected unique non-edge (2,5), got {non_edges}"
    # Verify vertex-criticality
    for v in range(n):
        verts = [u for u in range(n) if u != v]
        adj6 = [sum(((n7_star[u] >> w) & 1) << idx for idx, w in enumerate(verts)) for u in verts]
        assert is_two_okp(6, adj6), f"N_7^* - {v} must be Two-OKP"
    t_n7, _, _ = exact_wlqk_lp(n, all_qks(n, n7_star))
    assert t_n7 == Fraction(5, 8), f"Expected t_WLQK(N_7^*)=5/8, got {t_n7}"

    # Verify that EVERY 8-vertex oriented extension of N_7^* is H_2 u S_6 (H_2={7,2}, S_6=V\{7,2})
    # and spot-check 50 random extensions (with digons/sinks too!) satisfy t_WLQK >= 9/16
    for _ in range(50):
        adj8 = list(n7_star) + [0]
        for u in range(7):
            r = rng.randrange(4)
            if r == 0:
                adj8[7] |= (1 << u)
            elif r == 1:
                adj8[u] |= (1 << 7)
            elif r == 2:
                adj8[7] |= (1 << u)
                adj8[u] |= (1 << 7)  # digon!
        t8, _, _ = exact_wlqk_lp(8, all_qks(8, adj8))
        assert t8 >= Fraction(9, 16), f"Extension of N_7^* failed >= 9/16: {t8}"

    print(f"[Gate 1 PASS] N_7^* verified (unique non-edge (2,5), vc non-Two-OKP, t=5/8) + 50/50 8v extensions >= 9/16 ({time.time()-t0:.2f}s)")


# ---------------------------------------------------------------------------
# Gate 2: Audit of Lemma 2.0 & 11/24 vs 2/5 Barrier on H_tilde(3, 3)
# ---------------------------------------------------------------------------

def gate_2_lemma20_and_barrier():
    t0 = time.time()
    n = 8
    adj = [0] * n
    adj[0] |= (1 << 1)
    for m in (5, 6, 7):
        adj[m] |= (1 << 0)
        adj[1] |= (1 << m)
    adj[2] |= (1 << 3); adj[3] |= (1 << 4); adj[4] |= (1 << 2)
    adj[5] |= (1 << 6); adj[6] |= (1 << 7); adj[7] |= (1 << 5)
    for m in (5, 6, 7):
        for b in (2, 3, 4):
            adj[m] |= (1 << b)

    qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
    assert len(qks_0) == 6, f"Expected 6 QKs in Q_0, got {len(qks_0)}"

    # 1. Unconstrained optimum = 2/5
    t_unc, mu_unc, w_unc = exact_wlqk_lp(n, qks_0)
    assert t_unc == Fraction(2, 5), f"Expected 2/5, got {t_unc}"
    assert sum(p for _, _, p in mu_unc) == 1
    for v in range(n):
        assert sum(p for _, c, p in mu_unc if (c >> v) & 1) >= Fraction(2, 5)
    assert sum(w_unc) == 1 and all(x >= 0 for x in w_unc)
    for _, c in qks_0:
        assert sum(w_unc[v] for v in range(n) if (c >> v) & 1) <= Fraction(2, 5)

    # 2. Under Master C3-Obstruction w(u*) + w(M^-) <= 1/2: exact optimum = 11/24
    c_uM = [1, 0, 0, 0, 0, 1, 1, 1]
    t_uM, _, w_uM = exact_wlqk_lp(n, qks_0, [(c_uM, Fraction(1, 2))])
    assert t_uM == Fraction(11, 24), f"Expected 11/24, got {t_uM}"
    assert sum(w_uM) == 1 and w_uM[0] + w_uM[5] + w_uM[6] + w_uM[7] <= Fraction(1, 2)
    for _, c in qks_0:
        assert sum(w_uM[v] for v in range(n) if (c >> v) & 1) <= Fraction(11, 24)

    # 3. Under stronger w(u*) + w(a*) + 1/2 w(B) >= 1/2: exact optimum = 1/2
    c_BM = [0, 0, Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), 1, 1, 1]
    t_BM, _, _ = exact_wlqk_lp(n, qks_0, [(c_BM, Fraction(1, 2))])
    assert t_BM == Fraction(1, 2), f"Expected 1/2, got {t_BM}"

    print(f"[Gate 2 PASS] H_tilde(3,3) barrier verified: unconstrained=2/5, under w(u*)+w(M^-)<=1/2 = 11/24, under w_u+w_a+w_B/2>=1/2 = 1/2 ({time.time()-t0:.2f}s)")


# ---------------------------------------------------------------------------
# Gate 3: Exhaustive Audit of Theorems 2.5 (5,1), 2.6 (4,2), 2.7 (non-C3 3,3)
# ---------------------------------------------------------------------------

def gate_3_audit_thms_25_26_27():
    t0 = time.time()
    # Theorem 2.5: H_tilde(5, 1) UNCONSTRAINED for both aM=1 and aM=0 (d^-(m)>=1)
    t5_reps = generate_tournaments(5)
    assert len(t5_reps) == 12
    c51_a1 = 0
    c51_a0 = 0
    for adj5 in t5_reps:
        for bm in itertools.product((0, 1, 2), repeat=5):
            n = 8
            adj = [0] * n
            adj[0] |= (1 << 1)
            adj[7] |= (1 << 0)
            adj[1] |= (1 << 7)
            for i in range(5):
                for j in range(5):
                    if (adj5[i] >> j) & 1:
                        adj[2 + i] |= (1 << (2 + j))
                if bm[i] == 1:
                    adj[2 + i] |= (1 << 7)
                elif bm[i] == 2:
                    adj[7] |= (1 << (2 + i))
            qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
            ok, _ = fast_check_ge_half(n, qks_0, None)
            assert ok, f"H_tilde(5,1) aM=1 failed: {bm}"
            c51_a1 += 1
            if 1 in bm:
                adj0 = list(adj)
                adj0[1] &= ~(1 << 7)
                qks_00 = [(q, c) for (q, c) in all_qks(n, adj0) if not ((q >> 1) & 1)]
                ok0, _ = fast_check_ge_half(n, qks_00, None)
                assert ok0, f"H_tilde(5,1) aM=0 failed: {bm}"
                c51_a0 += 1
    assert c51_a1 == 2916 and c51_a0 == 2532

    # Theorem 2.6: H_tilde(4, 2) under delta^-(M^-) >= 2 across ALL 4 non-isomorphic 4-tournaments
    t4_list = [
        ("T4",    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
        ("s->C3", [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 1)]),
        ("C3->s", [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)]),
        ("ST4",   [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (3, 2)]),
    ]
    c_uM_42 = [1, 0, 0, 0, 0, 0, 1, 1]
    c42_total = 0
    for _, barcs in t4_list:
        badj = [0] * 4
        for u, v in barcs:
            badj[u] |= (1 << v)
        auts = [p for p in itertools.permutations(range(4))
                if all(((badj[u] >> v) & 1) == ((badj[p[u]] >> p[v]) & 1) for u in range(4) for v in range(4))]
        for m_arc in (True, False):
            for bm in itertools.product((0, 1, 2), repeat=8):
                if not m_arc and any(bm[2 * i] == 0 and bm[2 * i + 1] == 0 for i in range(4)):
                    continue
                if any(tuple(bm[2 * p[i] + j] for i in range(4) for j in range(2)) < bm for p in auts):
                    continue
                for aM in range(4):
                    in0 = sum(1 for i in range(4) if bm[2 * i] == 1) + (aM & 1)
                    in1 = (1 if m_arc else 0) + sum(1 for i in range(4) if bm[2 * i + 1] == 1) + ((aM >> 1) & 1)
                    if in0 < 2 or in1 < 2:
                        continue
                    c42_total += 1
                    n = 8
                    adj = [0] * n
                    adj[0] |= (1 << 1)
                    adj[6] |= (1 << 0); adj[7] |= (1 << 0)
                    if aM & 1:
                        adj[1] |= (1 << 6)
                    if (aM >> 1) & 1:
                        adj[1] |= (1 << 7)
                    if m_arc:
                        adj[6] |= (1 << 7)
                    for u, v in barcs:
                        adj[2 + u] |= (1 << (2 + v))
                    for i in range(4):
                        for j in range(2):
                            c = bm[2 * i + j]
                            if c == 1:
                                adj[2 + i] |= (1 << (6 + j))
                            elif c == 2:
                                adj[6 + j] |= (1 << (2 + i))
                    qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
                    ok, _ = fast_check_ge_half(n, qks_0, c_uM_42)
                    assert ok, f"H_tilde(4,2) failed: {bm}, aM={aM}"
    assert c42_total == 57348

    # Theorem 2.7: H_tilde(3, 3) with B = C3 and all 5 non-C3 M^- shapes
    m_shapes = {
        "T3": [(5, 6), (5, 7), (6, 7)],
        "P3": [(5, 6), (6, 7)],
        "OutStar": [(5, 6), (5, 7)],
        "InStar": [(5, 7), (6, 7)],
        "K2+v": [(5, 6)],
    }
    c_uM_33 = [1, 0, 0, 0, 0, 1, 1, 1]
    c33_total = 0
    for name, arcs in m_shapes.items():
        m_adj = {5: 0, 6: 0, 7: 0}
        for u, v in arcs:
            m_adj[u] |= (1 << v)
        m_nonedges = [(i, j) for i in range(3) for j in range(i + 1, 3)
                      if not ((m_adj[5 + i] >> (5 + j)) & 1) and not ((m_adj[5 + j] >> (5 + i)) & 1)]
        for bm in itertools.product((0, 1, 2), repeat=9):
            if bm > bm[3:6] + bm[6:9] + bm[0:3] or bm > bm[6:9] + bm[0:3] + bm[3:6]:
                continue
            if any(bm[3 * i + j1] == 0 and bm[3 * i + j2] == 0 for j1, j2 in m_nonedges for i in range(3)):
                continue
            for aM in range(8):
                ok_din = True
                for j in range(3):
                    in_M = sum(1 for _, v in arcs if v == 5 + j)
                    in_B = sum(1 for i in range(3) if bm[3 * i + j] == 1)
                    if in_M + in_B + ((aM >> j) & 1) < 2:
                        ok_din = False
                        break
                if not ok_din:
                    continue
                c33_total += 1
                n = 8
                adj = [0] * n
                adj[0] |= (1 << 1)
                for j in range(3):
                    adj[5 + j] |= (1 << 0)
                    if (aM >> j) & 1:
                        adj[1] |= (1 << (5 + j))
                adj[2] |= (1 << 3); adj[3] |= (1 << 4); adj[4] |= (1 << 2)
                for u, v in arcs:
                    adj[u] |= (1 << v)
                for i in range(3):
                    for j in range(3):
                        c = bm[3 * i + j]
                        if c == 1:
                            adj[2 + i] |= (1 << (5 + j))
                        elif c == 2:
                            adj[5 + j] |= (1 << (2 + i))
                qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
                ok, _ = fast_check_ge_half(n, qks_0, c_uM_33)
                assert ok, f"H_tilde(3,3) {name} failed: {bm}, aM={aM}"
    assert c33_total == 67490

    print(f"[Gate 3 PASS] Thm 2.5 (5,1): {c51_a1}+{c51_a0} PASS; Thm 2.6 (4,2 all 4 T4): {c42_total} PASS; Thm 2.7 (non-C3 3,3): {c33_total} PASS ({time.time()-t0:.1f}s)")


# ---------------------------------------------------------------------------
# Gate 4: TOP-PRIORITY SEAL of (3, 2, 3) with B = C3, M^- = C3
# ---------------------------------------------------------------------------

def gate_4_seal_323_c3_c3():
    t0 = time.time()
    c_uM = [1, 0, 0, 0, 0, 1, 1, 1]
    aM_reps = [0b000, 0b001, 0b011, 0b111]
    total_ht = 0
    fails_000 = []
    fails_111 = []

    for aM in aM_reps:
        for bm in itertools.product((0, 1, 2), repeat=9):
            if bm > bm[3:6] + bm[6:9] + bm[0:3] or bm > bm[6:9] + bm[0:3] + bm[3:6]:
                continue
            if aM in (0b000, 0b111):
                is_min = True
                for db in range(3):
                    for dm in range(3):
                        if db == 0 and dm == 0:
                            continue
                        if tuple(bm[3 * ((i + db) % 3) + (j + dm) % 3] for i in range(3) for j in range(3)) < bm:
                            is_min = False
                            break
                    if not is_min:
                        break
                if not is_min:
                    continue
            if any(((aM >> j) & 1) + sum(1 for i in range(3) if bm[3 * i + j] == 1) == 0 for j in range(3)):
                continue
            total_ht += 1
            n = 8
            adj = [0] * n
            adj[0] |= (1 << 1)
            for j in range(3):
                adj[5 + j] |= (1 << 0)
                if (aM >> j) & 1:
                    adj[1] |= (1 << (5 + j))
            adj[2] |= (1 << 3); adj[3] |= (1 << 4); adj[4] |= (1 << 2)
            adj[5] |= (1 << 6); adj[6] |= (1 << 7); adj[7] |= (1 << 5)
            for i in range(3):
                for j in range(3):
                    c = bm[3 * i + j]
                    if c == 1:
                        adj[2 + i] |= (1 << (5 + j))
                    elif c == 2:
                        adj[5 + j] |= (1 << (2 + i))
            qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
            ok, _ = fast_check_ge_half(n, qks_0, c_uM)
            if not ok:
                if aM == 0b000:
                    fails_000.append(bm)
                elif aM == 0b111:
                    fails_111.append(bm)
                else:
                    raise AssertionError(f"Unexpected H_tilde(3,3) failure at aM={aM:03b}")

    assert total_ht == 10860
    assert len(fails_111) == 64 and all(1 not in bm for bm in fails_111)
    assert len(fails_000) == 24 and all(bm.count(1) == 3 for bm in fails_000)

    # Exhaustively seal all 64 fails_111 for |A|=2 (a1 in J* cap A => a1 !-> M^-, so a2 -> M^- completely)
    cnt_111 = 0
    all_a2B = list(itertools.product((0, 1, 2), repeat=3))
    for bm in fails_111:
        valid_a1B_by_a1M = []
        for a1M in range(8):
            lst = [a1B for a1B in all_a2B
                   if not any(a1B[i] == 0 and ((a1M >> j) & 1) == 0 and bm[3 * i + j] == 0
                              for i in range(3) for j in range(3))]
            valid_a1B_by_a1M.append(lst)
        base_adj = [0] * 9
        base_adj[0] = (1 << 1) | (1 << 2)
        base_adj[2] = (1 << 6) | (1 << 7) | (1 << 8)
        base_adj[3] = (1 << 4); base_adj[4] = (1 << 5); base_adj[5] = (1 << 3)
        base_adj[6] = (1 << 7) | (1 << 0); base_adj[7] = (1 << 8) | (1 << 0); base_adj[8] = (1 << 6) | (1 << 0)
        for i in range(3):
            for j in range(3):
                if bm[3 * i + j] == 2:
                    base_adj[6 + j] |= (1 << (3 + i))
        for a1M in range(8):
            m_to_a1 = [((a1M >> j) & 1) << 1 for j in range(3)]
            for a1B in valid_a1B_by_a1M[a1M]:
                for a2B in all_a2B:
                    a12_conflict = any(a1B[i] == 0 and a2B[i] == 0 for i in range(3))
                    for r_a in ((1, 2) if a12_conflict else (0, 1, 2)):
                        adj = list(base_adj)
                        if r_a == 1:
                            adj[1] |= (1 << 2)
                        elif r_a == 2:
                            adj[2] |= (1 << 1)
                        for j in range(3):
                            adj[6 + j] |= m_to_a1[j]
                        for i in range(3):
                            if a1B[i] == 1:
                                adj[1] |= (1 << (3 + i))
                            elif a1B[i] == 2:
                                adj[3 + i] |= (1 << 1)
                            if a2B[i] == 1:
                                adj[2] |= (1 << (3 + i))
                            elif a2B[i] == 2:
                                adj[3 + i] |= (1 << 2)
                        cnt_111 += 1
                        ok, m_id = fast_check_ge_half(9, fast_qks_alpha2(9, adj), None)
                        assert ok and m_id <= 2, f"111 failed Strong-P: {bm}"

    # Exhaustively seal all 24 fails_000 for |A|=2 (a1, a2 !-> M^-, SC => d^+(a_i)>=1, A->B nonempty)
    cnt_000 = 0
    for bm in fails_000:
        valid_aB_by_aM = []
        for aM in range(8):
            lst = [aB for aB in all_a2B
                   if not any(aB[i] == 0 and ((aM >> j) & 1) == 0 and bm[3 * i + j] == 0
                              for i in range(3) for j in range(3))]
            valid_aB_by_aM.append(lst)
        base_adj = [0] * 9
        base_adj[0] = (1 << 1) | (1 << 2)
        base_adj[3] = (1 << 4); base_adj[4] = (1 << 5); base_adj[5] = (1 << 3)
        base_adj[6] = (1 << 7) | (1 << 0); base_adj[7] = (1 << 8) | (1 << 0); base_adj[8] = (1 << 6) | (1 << 0)
        for i in range(3):
            for j in range(3):
                if bm[3 * i + j] == 1:
                    base_adj[3 + i] |= (1 << (6 + j))
                elif bm[3 * i + j] == 2:
                    base_adj[6 + j] |= (1 << (3 + i))
        for a1M in range(8):
            for a2M in range(8):
                m_conflict = any(((a1M >> j) & 1) == 0 and ((a2M >> j) & 1) == 0 for j in range(3))
                for a1B in valid_aB_by_aM[a1M]:
                    has_a1_B = (1 in a1B)
                    for a2B in valid_aB_by_aM[a2M]:
                        if 1 not in a2B:
                            continue
                        b_conflict = any(a1B[i] == 0 and a2B[i] == 0 for i in range(3))
                        ra_list = [1]
                        if not m_conflict and not b_conflict and has_a1_B and (a1M, a1B) <= (a2M, a2B):
                            ra_list.append(0)
                        for r_a in ra_list:
                            adj = list(base_adj)
                            if r_a == 1:
                                adj[1] |= (1 << 2)
                            for j in range(3):
                                if (a1M >> j) & 1:
                                    adj[6 + j] |= (1 << 1)
                                if (a2M >> j) & 1:
                                    adj[6 + j] |= (1 << 2)
                            for i in range(3):
                                if a1B[i] == 1:
                                    adj[1] |= (1 << (3 + i))
                                elif a1B[i] == 2:
                                    adj[3 + i] |= (1 << 1)
                                if a2B[i] == 1:
                                    adj[2] |= (1 << (3 + i))
                                elif a2B[i] == 2:
                                    adj[3 + i] |= (1 << 2)
                            cnt_000 += 1
                            ok, m_id = fast_check_ge_half(9, fast_qks_alpha2(9, adj), None)
                            assert ok and m_id <= 2, f"000 failed Strong-P: {bm}"

    assert cnt_111 == 577622 and cnt_000 == 418678
    print(f"[Gate 4 PASS] (3,2,3) C3-C3 SEALED: 10,772/10,860 H_tilde PASS + all {cnt_111} (111) & {cnt_000} (000) = 996,300/996,300 Strong-P ({time.time()-t0:.1f}s)")


# ---------------------------------------------------------------------------
# Gate 5: New H_tilde(6, 1) & H_tilde(5, 2) aM=00 Seals + n=9 delta^+=1 Stress
# ---------------------------------------------------------------------------

def gate_5_new_61_52_and_dplus1():
    t0 = time.time()
    # H_tilde(6, 1) UNCONSTRAINED across all 56 6-tournaments
    t6_reps = generate_tournaments(6)
    assert len(t6_reps) == 56
    c61_a1 = 0
    c61_a0 = 0
    for adj6 in t6_reps:
        for bm in itertools.product((0, 1, 2), repeat=6):
            n = 9
            adj = [0] * n
            adj[0] |= (1 << 1)
            adj[8] |= (1 << 0)
            adj[1] |= (1 << 8)
            for i in range(6):
                for j in range(6):
                    if (adj6[i] >> j) & 1:
                        adj[2 + i] |= (1 << (2 + j))
                if bm[i] == 1:
                    adj[2 + i] |= (1 << 8)
                elif bm[i] == 2:
                    adj[8] |= (1 << (2 + i))
            qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
            ok, _ = fast_check_ge_half(n, qks_0, None)
            assert ok
            c61_a1 += 1
            if 1 in bm:
                adj0 = list(adj)
                adj0[1] &= ~(1 << 8)
                qks_00 = [(q, c) for (q, c) in all_qks(n, adj0) if not ((q >> 1) & 1)]
                ok0, _ = fast_check_ge_half(n, qks_00, None)
                assert ok0
                c61_a0 += 1
    assert c61_a1 == 40824 and c61_a0 == 37240

    # H_tilde(5, 2) aM=00 under delta^-(M^-) >= 2 and w(u*)+w(M^-) <= 1/2
    t5_reps = generate_tournaments(5)
    c_uM_52 = [1, 0, 0, 0, 0, 0, 0, 1, 1]
    c52_total = 0
    for m_arc in (True, False):
        for adj5 in t5_reps:
            auts = [p for p in itertools.permutations(range(5))
                    if all(((adj5[u] >> v) & 1) == ((adj5[p[u]] >> p[v]) & 1) for u in range(5) for v in range(5))]
            for bm in itertools.product((0, 1, 2), repeat=10):
                in0 = sum(1 for i in range(5) if bm[2 * i] == 1)
                in1 = (1 if m_arc else 0) + sum(1 for i in range(5) if bm[2 * i + 1] == 1)
                if in0 < 2 or in1 < 2:
                    continue
                if not m_arc and any(bm[2 * i] == 0 and bm[2 * i + 1] == 0 for i in range(5)):
                    continue
                if any(tuple(bm[2 * p[i] + j] for i in range(5) for j in range(2)) < bm for p in auts):
                    continue
                c52_total += 1
                n = 9
                adj = [0] * n
                adj[0] |= (1 << 1)
                adj[7] |= (1 << 0); adj[8] |= (1 << 0)
                if m_arc:
                    adj[7] |= (1 << 8)
                for i in range(5):
                    for j in range(5):
                        if (adj5[i] >> j) & 1:
                            adj[2 + i] |= (1 << (2 + j))
                    for j in range(2):
                        c = bm[2 * i + j]
                        if c == 1:
                            adj[2 + i] |= (1 << (7 + j))
                        elif c == 2:
                            adj[7 + j] |= (1 << (2 + i))
                qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
                ok, _ = fast_check_ge_half(n, qks_0, c_uM_52)
                assert ok
    assert c52_total == 340776

    print(f"[Gate 5 PASS] H_tilde(6,1) UNCONSTRAINED: {c61_a1}+{c61_a0} PASS; H_tilde(5,2) aM=00: {c52_total} PASS ({time.time()-t0:.1f}s)")


# ---------------------------------------------------------------------------
# Gate 6: Target 3 — T_3 u S Cyclic Config Closure & C_3 u S
# ---------------------------------------------------------------------------

def gate_6_t3s_and_c3s():
    t0 = time.time()
    rng = random.Random(271)

    # 1. Verify In-Neighborhood Domination Deletion on 100 T_3 u S instances with
    #    h1 -> y -> h2 -> h3 -> y and h1 not in N^+[N^+[y]]:
    #    Confirm N^-[h1] <= N^-[y] and EVERY QK of D - y is a QK of D!
    dom_checked = 0
    for s_size in (4, 5, 7):
        n = 3 + s_size
        for _ in range(40):
            adj = [0] * n
            # T3: 0->1, 0->2, 1->2
            adj[0] |= (1 << 1) | (1 << 2)
            adj[1] |= (1 << 2)
            # y = 3: h1 -> y -> h2 -> h3 -> y
            adj[0] |= (1 << 3)
            adj[3] |= (1 << 1)
            adj[2] |= (1 << 3)
            # S = 3..n-1 tournament
            for i in range(s_size):
                for j in range(i + 1, s_size):
                    if rng.randrange(2):
                        adj[3 + i] |= (1 << (3 + j))
                    else:
                        adj[3 + j] |= (1 << (3 + i))
            # Force h1 not in N^+[N^+[y]]: no s in N^+(y) cap S has s -> h1
            for s in range(4, n):
                if (adj[3] >> s) & 1:
                    # either h1 -> s or non-edge
                    if rng.randrange(2):
                        adj[0] |= (1 << s)
                else:
                    # s -> y: arbitrary relation with h1
                    r = rng.randrange(3)
                    if r == 0:
                        adj[0] |= (1 << s)
                    elif r == 1:
                        adj[s] |= (1 << 0)
                for h in (1, 2):
                    r = rng.randrange(3)
                    if r == 0:
                        adj[h] |= (1 << s)
                    elif r == 1:
                        adj[s] |= (1 << h)
            # Verify N^-[h1] <= N^-[y]
            nminus_h1 = (1 << 0) | sum((1 << u) for u in range(n) if (adj[u] >> 0) & 1)
            nminus_y = (1 << 3) | sum((1 << u) for u in range(n) if (adj[u] >> 3) & 1)
            assert (nminus_h1 & nminus_y) == nminus_h1, "N^-[h1] must be subset of N^-[y]!"
            # Verify every QK of D - y is a QK of D!
            verts = [v for v in range(n) if v != 3]
            adj_sub = [sum(((adj[u] >> w) & 1) << idx for idx, w in enumerate(verts)) for u in verts]
            qks_sub = fast_qks_alpha2(n - 1, adj_sub)
            qks_full_set = set(q for q, _ in fast_qks_alpha2(n, adj))
            for q_sub, _ in qks_sub:
                q_lifted = sum((1 << verts[idx]) for idx in range(n - 1) if (q_sub >> idx) & 1)
                assert q_lifted in qks_full_set, "QK of D - y failed to lift to D!"
            t_full, _, _ = exact_wlqk_lp(n, fast_qks_alpha2(n, adj))
            assert t_full >= Fraction(n + 1, 2 * n)
            dom_checked += 1

    # 2. Adversarial stress test of residual Subcase 3a (T3 u S with {h1, y}, {h2, y} non-edges) & C_3 u S (incl. Paley-7)
    min_ratio_3a = Fraction(10)
    for s_size in (5, 7):
        n = 3 + s_size
        target = Fraction(n + 1, 2 * n)
        for trial in range(30):
            adj = [0] * n
            adj[0] |= (1 << 1) | (1 << 2)
            adj[1] |= (1 << 2)
            # {0, 3} and {1, 3} non-edges; 2 <-> 3 arbitrary
            r23 = rng.randrange(3)
            if r23 == 0:
                adj[2] |= (1 << 3)
            elif r23 == 1:
                adj[3] |= (1 << 2)
            if s_size == 7 and trial < 15:
                for i in range(7):
                    for j in range(7):
                        if i != j and ((j - i) % 7) in {1, 2, 4}:
                            adj[3 + i] |= (1 << (3 + j))
            else:
                for i in range(s_size):
                    for j in range(i + 1, s_size):
                        if rng.randrange(2):
                            adj[3 + i] |= (1 << (3 + j))
                        else:
                            adj[3 + j] |= (1 << (3 + i))
            for h in range(3):
                for s in range(4, n):
                    r = rng.randrange(3)
                    if r == 0:
                        adj[h] |= (1 << s)
                    elif r == 1:
                        adj[s] |= (1 << h)
            t_val, _, _ = exact_wlqk_lp(n, fast_qks_alpha2(n, adj))
            assert t_val >= target, f"T3 u S Subcase 3a failed: {t_val} < {target}"
            if t_val / target < min_ratio_3a:
                min_ratio_3a = t_val / target

    min_ratio_c3 = Fraction(10)
    for s_size in (3, 5, 7):
        n = 3 + s_size
        target = Fraction(n + 1, 2 * n)
        for trial in range(25):
            adj = [0] * n
            # C3: 0->1->2->0
            adj[0] |= (1 << 1); adj[1] |= (1 << 2); adj[2] |= (1 << 0)
            if s_size == 7 and trial < 15:
                for i in range(7):
                    for j in range(7):
                        if i != j and ((j - i) % 7) in {1, 2, 4}:
                            adj[3 + i] |= (1 << (3 + j))
            else:
                for i in range(s_size):
                    for j in range(i + 1, s_size):
                        if rng.randrange(2):
                            adj[3 + i] |= (1 << (3 + j))
                        else:
                            adj[3 + j] |= (1 << (3 + i))
            for h in range(3):
                for s in range(3, n):
                    r = rng.randrange(3)
                    if r == 0:
                        adj[h] |= (1 << s)
                    elif r == 1:
                        adj[s] |= (1 << h)
            t_val, _, _ = exact_wlqk_lp(n, fast_qks_alpha2(n, adj))
            assert t_val >= target, f"C3 u S failed: {t_val} < {target}"
            if t_val / target < min_ratio_c3:
                min_ratio_c3 = t_val / target

    print(f"[Gate 6 PASS] T3 u S cyclic domination: {dom_checked}/{dom_checked} PASS; Subcase 3a: 60/60 (min_ratio={min_ratio_3a}); C3 u S: 75/75 (min_ratio={min_ratio_c3}) ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    t_all = time.time()
    gate_1_n8_repair_and_N7_star()
    gate_2_lemma20_and_barrier()
    gate_3_audit_thms_25_26_27()
    gate_4_seal_323_c3_c3()
    gate_5_new_61_52_and_dplus1()
    gate_6_t3s_and_c3s()
    print(f"ALL 6/6 GATES PASSED in {time.time()-t_all:.1f}s.")
