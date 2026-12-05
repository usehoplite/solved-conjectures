#!/usr/bin/env python3
r"""
Exact integer / fractions.Fraction verifier for SQK Lane 197:
  Suite 1: Independent Audit of Lane 194 (Thm 3.1 Out-Star CL, Thm 3.2 |K|<=2 + Digon Upgrade, HDLottery_{-v} Closures)
  Suite 2: Kernel-Perfect CL Lemma & Universal |K|=3 Kernel Theorem (Strong P, JointStrongSim, HDLottery_{-v})
  Suite 3: Broad Universal Closures for HDLottery_{-v}(S) (Blow-Up Equivalence, Semicomplete, QT/Ext-SC, alpha<=2 |V\K|<=2)
"""

import random
import sys
from fractions import Fraction


# ---------------------------------------------------------------------------
# Core exact digraph utilities (bitmask representation)
# ---------------------------------------------------------------------------

def n_plus(adj, mask):
    out = 0
    m = mask
    while m:
        lb = m & -m
        out |= adj[lb.bit_length() - 1]
        m ^= lb
    return out


def n_plus_closed(adj, mask):
    return mask | n_plus(adj, mask)


def n_minus_vertex(n, adj, v):
    res = 0
    bit = 1 << v
    for u in range(n):
        if adj[u] & bit:
            res |= (1 << u)
    return res


def is_independent(adj, mask):
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lb
    return True


def is_qk(n, adj, mask, sub=None):
    """Check if mask is a quasi-kernel of D[sub] (or full D if sub is None)."""
    full = ((1 << n) - 1) if sub is None else sub
    if full == 0:
        return mask == 0
    if (mask & ~full) != 0:
        return False
    if not is_independent(adj, mask):
        return False
    n1 = n_plus(adj, mask) & full
    cov = mask | n1
    if cov == full:
        return True
    n2 = n_plus(adj, n1) & full
    return (cov | n2) == full


def is_out_kernel(n, adj, mask, sub=None):
    full = ((1 << n) - 1) if sub is None else sub
    if full == 0:
        return mask == 0
    if (mask & ~full) != 0:
        return False
    if not is_independent(adj, mask):
        return False
    return (n_plus_closed(adj, mask) & full) == full


def is_source_free(n, adj):
    reached = 0
    for u in range(n):
        reached |= adj[u]
    return reached == (1 << n) - 1


def find_qk_chvatal_lovasz(n, adj, sub):
    """Constructive Chvatal-Lovasz algorithm returning a QK of D[sub]."""
    if sub == 0:
        return 0
    lb = sub & -sub
    v = lb.bit_length() - 1
    rem = sub & ~(lb | adj[v])
    q_rem = find_qk_chvatal_lovasz(n, adj, rem)
    if (n_plus(adj, q_rem) & lb) == 0:
        return q_rem | lb
    return q_rem


def find_out_kernel(n, adj, sub):
    """Exact backtracking search for an out-kernel of D[sub]; returns mask or None."""
    if sub == 0:
        return 0
    verts = [u for u in range(n) if (sub >> u) & 1]

    def bt(idx, mask, forb):
        if idx == len(verts):
            if (n_plus_closed(adj, mask) & sub) == sub:
                return mask
            return None
        u = verts[idx]
        if not ((forb >> u) & 1) and (adj[u] & mask) == 0:
            nf = forb | adj[u]
            for v in verts[idx + 1:]:
                if (adj[v] >> u) & 1:
                    nf |= (1 << v)
            res = bt(idx + 1, mask | (1 << u), nf)
            if res is not None:
                return res
        return bt(idx + 1, mask, forb)

    return bt(0, 0, 0)


def is_okp(n, adj, sub):
    """Exhaustively check if D[sub] is out-kernel-perfect (small |sub|)."""
    verts = [u for u in range(n) if (sub >> u) & 1]
    k = len(verts)
    for bits in range(1, 1 << k):
        s = 0
        for i in range(k):
            if (bits >> i) & 1:
                s |= (1 << verts[i])
        if find_out_kernel(n, adj, s) is None:
            return False
    return True


def all_qks(n, adj):
    qks = []
    full = (1 << n) - 1

    def bt(idx, mask, forb):
        if idx == n:
            if mask == 0:
                return
            n1 = n_plus(adj, mask)
            cov = mask | n1
            if cov == full:
                qks.append(mask)
                return
            if (cov | n_plus(adj, n1)) == full:
                qks.append(mask)
            return
        bt(idx + 1, mask, forb)
        if not ((forb >> idx) & 1) and (adj[idx] & mask) == 0:
            nf = forb | adj[idx]
            for v in range(idx + 1, n):
                if (adj[v] >> idx) & 1:
                    nf |= (1 << v)
            bt(idx + 1, mask | (1 << idx), nf)

    bt(0, 0, 0)
    return qks


def verify_jss_distribution(n, adj, dist):
    """Exact Fraction check of JointStrongSim(D) for dist = list of (qk_mask, Fraction)."""
    assert sum(p for _, p in dist) == Fraction(1), "Weights do not sum to 1"
    for q, p in dist:
        assert p >= 0, "Negative weight"
        assert is_qk(n, adj, q), f"Mask {q} is not a QK"
    for u in range(n):
        bit = 1 << u
        p_in = sum(p for q, p in dist if (q & bit))
        p_cov = sum(p for q, p in dist if (n_plus_closed(adj, q) & bit))
        assert p_in <= Fraction(1, 2), f"JSS in-prob failed at {u}: {p_in}"
        assert p_cov >= Fraction(1, 2), f"JSS cov-prob failed at {u}: {p_cov}"


def verify_hdlottery_minus_v(n, adj, dist, v):
    """Exact Fraction check of HDLottery_{-v}(D) for dist = list of (qk_mask, Fraction)."""
    assert sum(p for _, p in dist) == Fraction(1), "Weights do not sum to 1"
    for q, p in dist:
        assert p >= 0, "Negative weight"
        assert is_qk(n, adj, q), f"Mask {q} is not a QK"
    for u in range(n):
        bit = 1 << u
        if u == v:
            val = sum(
                p * (Fraction(1, 2) if (q & bit) else (Fraction(1) if (n_plus(adj, q) & bit) else Fraction(0)))
                for q, p in dist
            )
            assert val >= Fraction(1, 2), f"HDLottery_{{-{v}}} failed at v={v}: {val}"
        else:
            p_in = sum(p for q, p in dist if (q & bit))
            p_cov = sum(p for q, p in dist if (n_plus_closed(adj, q) & bit))
            assert p_in <= Fraction(1, 2), f"HDLottery_{{-{v}}} in-prob failed at {u}: {p_in}"
            assert p_cov >= Fraction(1, 2), f"HDLottery_{{-{v}}} cov-prob failed at {u}: {p_cov}"


def verify_full_hdlottery(n, adj, dist):
    """Exact Fraction check of FULL HDLottery(D)."""
    assert sum(p for _, p in dist) == Fraction(1), "Weights do not sum to 1"
    for q, p in dist:
        assert p >= 0, "Negative weight"
        assert is_qk(n, adj, q), f"Mask {q} is not a QK"
    for u in range(n):
        bit = 1 << u
        p_in = sum(p for q, p in dist if (q & bit))
        val = sum(
            p * (Fraction(1, 2) if (q & bit) else (Fraction(1) if (n_plus(adj, q) & bit) else Fraction(0)))
            for q, p in dist
        )
        assert p_in <= Fraction(1, 2), f"Full HDLottery in-prob failed at {u}: {p_in}"
        assert val >= Fraction(1, 2), f"Full HDLottery cov-prob failed at {u}: {val}"


# ---------------------------------------------------------------------------
# Exact Fraction Simplex solver for max t s.t. A p >= t, sum p = 1, p >= 0
# ---------------------------------------------------------------------------

def solve_maximin_exact(matrix):
    """
    Exact Fraction simplex solver (Bland's rule) for:
      maximize t
      subject to sum_j matrix[i][j] * p_j - t >= 0  for all i=0..R-1
                 sum_j p_j = 1, p_j >= 0, t >= 0.
    Assumes all entries of matrix are >= 0. Returns (t_opt, p_vec) as exact Fractions.
    """
    R = len(matrix)
    C = len(matrix[0])
    ncols = C + 1 + R
    tab = []
    for i in range(R):
        row = [Fraction(0)] * (ncols + 1)
        for j in range(1, C):
            row[j] = matrix[i][0] - matrix[i][j]
        row[C] = Fraction(1)
        row[C + 1 + i] = Fraction(1)
        row[ncols] = matrix[i][0]
        tab.append(row)
    row_sum = [Fraction(0)] * (ncols + 1)
    for j in range(C):
        row_sum[j] = Fraction(1)
    row_sum[ncols] = Fraction(1)
    tab.append(row_sum)
    obj = [Fraction(0)] * (ncols + 1)
    obj[C] = Fraction(-1)
    tab.append(obj)

    basis = [C + 1 + i for i in range(R)] + [0]
    m_rows = R + 1

    while True:
        enter = -1
        for j in range(ncols):
            if tab[m_rows][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m_rows):
            a = tab[i][enter]
            if a > 0:
                ratio = tab[i][ncols] / a
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        assert leave != -1, "Unbounded LP"
        piv = tab[leave][enter]
        for j in range(ncols + 1):
            tab[leave][j] /= piv
        for i in range(m_rows + 1):
            if i == leave:
                continue
            factor = tab[i][enter]
            if factor != 0:
                for j in range(ncols + 1):
                    tab[i][j] -= factor * tab[leave][j]
        basis[leave] = enter

    p = [Fraction(0)] * C
    t_opt = Fraction(0)
    for i in range(m_rows):
        b = basis[i]
        if b < C:
            p[b] = tab[i][ncols]
        elif b == C:
            t_opt = tab[i][ncols]
    return t_opt, p


# ---------------------------------------------------------------------------
# Constructive Theorems
# ---------------------------------------------------------------------------

def out_star_cl(n, adj, a1, B_mask):
    """Constructive Theorem 3.1 (Out-Star Chvatal-Lovasz Lemma)."""
    assert ((adj[a1] & B_mask) == B_mask), "B must be subset of N+(a1)"
    assert is_independent(adj, B_mask), "B must be independent"
    full = (1 << n) - 1
    S0 = (1 << a1) | B_mask
    forb = (adj[a1] | n_plus(adj, B_mask)) & ~S0
    R = full & ~(S0 | forb)
    q_R = find_qk_chvatal_lovasz(n, adj, R)
    n1_R = n_plus(adj, q_R)
    if not ((n1_R >> a1) & 1):
        Q = q_R | (1 << a1)
    else:
        B_prime = B_mask & ~n1_R
        Q = q_R | B_prime
    assert is_qk(n, adj, Q)
    assert (Q & forb) == 0
    return Q


def kernel_perfect_cl(n, adj, H_mask):
    """Constructive Kernel-Perfect Chvatal-Lovasz Lemma."""
    full = (1 << n) - 1
    forb = n_plus(adj, H_mask) & ~H_mask
    R = full & ~(H_mask | forb)
    q_R = find_qk_chvatal_lovasz(n, adj, R)
    H_prime = H_mask & ~n_plus(adj, q_R)
    K_Hp = find_out_kernel(n, adj, H_prime)
    assert K_Hp is not None, "D[H] was not out-kernel-perfect!"
    Q = q_R | K_Hp
    assert is_qk(n, adj, Q)
    assert (Q & forb) == 0
    return Q


def k2_disjoint_and_hd_minus_v(n, adj, K_mask):
    """
    Constructive Universal |K|<=2 Theorem (arbitrary digons, sinks, non-SC):
    Returns (Q_disj, hd_dists) where Q_disj is a QK disjoint from K,
    and hd_dists[v] is an exact Fraction distribution certifying HDLottery_{-v}(D) for every v.
    """
    ks = [u for u in range(n) if (K_mask >> u) & 1]
    assert 1 <= len(ks) <= 2 and is_out_kernel(n, adj, K_mask)
    if len(ks) == 1:
        k1 = ks[0]
        in_k1 = n_minus_vertex(n, adj, k1)
        assert in_k1 != 0
        a1 = (in_k1 & -in_k1).bit_length() - 1
        q2 = out_star_cl(n, adj, a1, 0)
        assert (q2 & K_mask) == 0
        hd_dists = {}
        for v in range(n):
            if v == k1:
                hd_dists[v] = [(K_mask, Fraction(1))]
            else:
                hd_dists[v] = [(K_mask, Fraction(1, 2)), (q2, Fraction(1, 2))]
        return q2, hd_dists

    k1, k2 = ks
    in1 = n_minus_vertex(n, adj, k1)
    in2 = n_minus_vertex(n, adj, k2)
    assert in1 != 0 and in2 != 0
    shared = in1 & in2
    if shared:
        a = (shared & -shared).bit_length() - 1
        q_disj = out_star_cl(n, adj, a, 0)
    else:
        a1 = (in1 & -in1).bit_length() - 1
        a2 = (in2 & -in2).bit_length() - 1
        q_disj = kernel_perfect_cl(n, adj, (1 << a1) | (1 << a2))
    assert (q_disj & K_mask) == 0

    hd_dists = {}
    for v in range(n):
        if not ((K_mask >> v) & 1):
            hd_dists[v] = [(K_mask, Fraction(1, 2)), (q_disj, Fraction(1, 2))]
        else:
            ki = v
            kj = k2 if v == k1 else k1
            in_j = n_minus_vertex(n, adj, kj)
            aj = (in_j & -in_j).bit_length() - 1
            full = (1 << n) - 1
            R = full & ~(n_plus_closed(adj, (1 << ki) | (1 << aj)))
            q_R = find_qk_chvatal_lovasz(n, adj, R)
            n1_R = n_plus(adj, q_R)
            ki_to_aj = bool((adj[ki] >> aj) & 1)
            aj_to_ki = bool((adj[aj] >> ki) & 1)
            if ki_to_aj:
                if not ((n1_R >> ki) & 1):
                    q_prime = q_R | (1 << ki)
                else:
                    q_prime = q_R | (0 if ((n1_R >> aj) & 1) else (1 << aj))
            elif aj_to_ki:
                if not ((n1_R >> aj) & 1):
                    q_prime = q_R | (1 << aj)
                elif (n1_R >> ki) & 1:
                    q_prime = q_R
                else:
                    q_prime = q_R | (1 << ki)
            else:
                add = ((1 << ki) | (1 << aj)) & ~n1_R
                q_prime = q_R | add
            hd_dists[v] = [(K_mask, Fraction(1, 2)), (q_prime, Fraction(1, 2))]
    return q_disj, hd_dists


def k3_strong_p_constructive(n, adj, K_mask):
    """
    Constructive Universal |K|=3 Kernel Theorem (arbitrary digons, sinks, non-SC):
    Returns (case_label, Q1, Q2, extra_case2_qs) where Q1, Q2 are disjoint QKs with
    N+[Q1] u N+[Q2] = V!
    """
    ks = [u for u in range(n) if (K_mask >> u) & 1]
    assert len(ks) == 3 and is_out_kernel(n, adj, K_mask)
    A = [n_minus_vertex(n, adj, k) for k in ks]
    assert all(a != 0 for a in A)
    verts_A = [[u for u in range(n) if (a >> u) & 1] for a in A]
    for a1 in verts_A[0]:
        for a2 in verts_A[1]:
            for a3 in verts_A[2]:
                H = (1 << a1) | (1 << a2) | (1 << a3)
                if is_okp(n, adj, H):
                    q2 = kernel_perfect_cl(n, adj, H)
                    assert (q2 & K_mask) == 0
                    return "case1_disj_K", K_mask, q2, None

    a0, a1, a2 = verts_A[0][0], verts_A[1][0], verts_A[2][0]
    if (adj[a1] >> a0) & 1:
        ks = [ks[0], ks[2], ks[1]]
        A = [A[0], A[2], A[1]]
        verts_A = [verts_A[0], verts_A[2], verts_A[1]]
    for i in range(3):
        j = (i + 1) % 3
        for u in verts_A[i]:
            for v in verts_A[j]:
                assert ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1)

    Q_single = []
    for ell in range(3):
        i = (ell + 1) % 3
        j = (ell + 2) % 3
        q_ell = kernel_perfect_cl(n, adj, (1 << verts_A[i][0]) | (1 << verts_A[j][0]))
        if (q_ell & K_mask) == 0:
            return "case1_disj_K", K_mask, q_ell, None
        assert (q_ell & K_mask) == (1 << ks[ell])
        Q_single.append(q_ell)

    full = (1 << n) - 1
    found_23a = None
    for i in range(3):
        ip1 = (i + 1) % 3
        pair_cov = adj[ks[i]] | adj[ks[ip1]]
        for ai in verts_A[i]:
            if (pair_cov >> ai) & 1:
                found_23a = (i, ai)
                break
        if found_23a is not None:
            break

    if found_23a is not None:
        i, ai = found_23a
        ip1 = (i + 1) % 3
        ip2 = (i + 2) % 3
        aip2 = verts_A[ip2][0]
        K_pair = (1 << ks[i]) | (1 << ks[ip1])
        R = full & ~(n_plus_closed(adj, K_pair | (1 << ai) | (1 << aip2)))
        q_R = find_qk_chvatal_lovasz(n, adj, R)
        if ((n_plus(adj, K_pair | q_R) >> aip2) & 1):
            Q1 = q_R | K_pair
        else:
            Q1 = q_R | K_pair | (1 << aip2)
        Q2 = Q_single[ip2]
        assert is_qk(n, adj, Q1) and is_qk(n, adj, Q2)
        assert (Q1 & Q2) == 0
        assert (n_plus_closed(adj, Q1) | n_plus_closed(adj, Q2)) == full
        return "case2_3a", Q1, Q2, Q_single
    else:
        a1 = verts_A[1][0]
        a2 = verts_A[2][0]
        K_pair = (1 << ks[0]) | (1 << ks[1])
        R = full & ~(n_plus_closed(adj, K_pair | (1 << a1) | (1 << a2)))
        q_R = find_qk_chvatal_lovasz(n, adj, R)
        Q1 = q_R | K_pair
        Q2 = Q_single[2]
        assert is_qk(n, adj, Q1) and is_qk(n, adj, Q2)
        assert (Q1 & Q2) == 0
        assert (n_plus_closed(adj, Q1) | n_plus_closed(adj, Q2)) == full
        return "case2_3b", Q1, Q2, Q_single


def semicomplete_full_hdlottery(n, adj):
    """Exact Fraction constructive proof of FULL HDLottery(S) for source-free semicomplete S."""
    M = []
    for w in range(n):
        row = []
        for u in range(n):
            if u == w:
                row.append(Fraction(1, 2))
            elif (adj[u] >> w) & 1:
                row.append(Fraction(1))
            else:
                row.append(Fraction(0))
        M.append(row)
    t_opt, p = solve_maximin_exact(M)
    assert t_opt >= Fraction(1, 2)
    full = (1 << n) - 1
    changed = True
    while changed:
        changed = False
        for u in range(n):
            if p[u] > 0 and not is_qk(n, adj, 1 << u):
                cov = n_plus_closed(adj, 1 << u)
                cov |= n_plus(adj, adj[u])
                miss = full & ~cov
                w = (miss & -miss).bit_length() - 1
                p[w] += p[u]
                p[u] = Fraction(0)
                changed = True
                break
    for w in range(n):
        if p[w] > Fraction(1, 2):
            in_w = n_minus_vertex(n, adj, w)
            assert in_w != 0
            a = (in_w & -in_w).bit_length() - 1
            return [(1 << w, Fraction(1, 2)), (1 << a, Fraction(1, 2))]
    return [(1 << u, p[u]) for u in range(n) if p[u] > 0]


def blowup_vertex_with_ck(n, adj, v, k):
    """Construct S[v <- C_{2k+1}(1, ..., k)]."""
    sz = 2 * k + 1
    N = n - 1 + sz
    old_to_new = {}
    idx = 0
    for u in range(n):
        if u != v:
            old_to_new[u] = idx
            idx += 1
    base = n - 1
    new_adj = [0] * N
    for i in range(sz):
        for step in range(1, k + 1):
            j = (i + step) % sz
            new_adj[base + i] |= (1 << (base + j))
    for u in range(n):
        for w in range(n):
            if not ((adj[u] >> w) & 1):
                continue
            if u != v and w != v:
                new_adj[old_to_new[u]] |= (1 << old_to_new[w])
            elif u == v and w != v:
                nw = old_to_new[w]
                for i in range(sz):
                    new_adj[base + i] |= (1 << nw)
            elif u != v and w == v:
                nu = old_to_new[u]
                for i in range(sz):
                    new_adj[nu] |= (1 << (base + i))
    return N, new_adj, old_to_new, base


# ---------------------------------------------------------------------------
# Suite 1: Independent Audit of Lane 194
# ---------------------------------------------------------------------------

def run_suite_1():
    print("=== Suite 1: Independent Audit of Lane 194 ===")
    rng = random.Random(19701)

    count_31 = 0
    edge_empty_B = 0
    edge_digon_aB = 0
    edge_digon_BN = 0
    edge_has_sink = 0
    edge_has_source = 0
    for trial in range(1500):
        n = rng.randint(2, 10)
        adj = [0] * n
        p = rng.uniform(0.05, 0.75)
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    adj[u] |= (1 << v)
        a1 = rng.randrange(n)
        out_a1 = [u for u in range(n) if (adj[a1] >> u) & 1]
        rng.shuffle(out_a1)
        B_mask = 0
        if trial % 10 != 0:
            for u in out_a1:
                if rng.random() < 0.6 and is_independent(adj, B_mask | (1 << u)):
                    B_mask |= (1 << u)
        if trial % 5 == 0 and B_mask:
            b0 = (B_mask & -B_mask).bit_length() - 1
            adj[b0] |= (1 << a1)
        out_star_cl(n, adj, a1, B_mask)
        count_31 += 1
        if B_mask == 0:
            edge_empty_B += 1
        if (n_plus(adj, B_mask) >> a1) & 1:
            edge_digon_aB += 1
        if any(((adj[u] & B_mask) != 0) for u in range(n) if (n_plus(adj, B_mask) >> u) & 1):
            edge_digon_BN += 1
        if any(adj[u] == 0 for u in range(n)):
            edge_has_sink += 1
        if not is_source_free(n, adj):
            edge_has_source += 1
    print(f"  [PASS] 1.1 Thm 3.1 (Out-Star CL): {count_31}/1500 PASS "
          f"(empty_B={edge_empty_B}, digon_a1_B={edge_digon_aB}, digon_B_NB={edge_digon_BN}, "
          f"sinks={edge_has_sink}, sources={edge_has_source}).")

    tested_k1 = tested_k2_ori = tested_k2_dig = 0
    for mode in ("k1", "k2_ori", "k2_dig"):
        target = 100 if mode == "k1" else 450
        cnt = 0
        while cnt < target:
            n = rng.randint(2 if mode == "k1" else 4, 9)
            adj = [0] * n
            if mode == "k1":
                K_mask = 1
                for u in range(1, n):
                    adj[0] |= (1 << u)
                p = rng.uniform(0.1, 0.7)
                for u in range(1, n):
                    for v in range(n):
                        if u != v and rng.random() < p:
                            adj[u] |= (1 << v)
                if n_minus_vertex(n, adj, 0) == 0:
                    adj[rng.randint(1, n - 1)] |= 1
            else:
                K_mask = 3
                for u in range(2, n):
                    c = rng.randint(1, 3)
                    if c & 1: adj[0] |= (1 << u)
                    if c & 2: adj[1] |= (1 << u)
                p = rng.uniform(0.1, 0.65)
                for u in range(n):
                    for v in range(u + 1, n):
                        if u < 2 and v < 2: continue
                        if mode == "k2_ori":
                            if u < 2:
                                if not ((adj[u] >> v) & 1) and rng.random() < p:
                                    adj[v] |= (1 << u)
                            else:
                                r = rng.random()
                                if r < p * 0.5: adj[u] |= (1 << v)
                                elif r < p: adj[v] |= (1 << u)
                        else:
                            if rng.random() < p: adj[u] |= (1 << v)
                            if rng.random() < p: adj[v] |= (1 << u)
                for k in (0, 1):
                    if n_minus_vertex(n, adj, k) == 0:
                        cands = [u for u in range(2, n) if mode == "k2_dig" or not ((adj[k] >> u) & 1)]
                        if not cands: continue
                        adj[rng.choice(cands)] |= (1 << k)
            if not is_source_free(n, adj) or not is_out_kernel(n, adj, K_mask):
                continue
            q_disj, hd_dists = k2_disjoint_and_hd_minus_v(n, adj, K_mask)
            verify_jss_distribution(n, adj, [(K_mask, Fraction(1, 2)), (q_disj, Fraction(1, 2))])
            for v in range(n):
                verify_hdlottery_minus_v(n, adj, hd_dists[v], v)
            cnt += 1
        if mode == "k1": tested_k1 = cnt
        elif mode == "k2_ori": tested_k2_ori = cnt
        else: tested_k2_dig = cnt
    print(f"  [PASS] 1.2 Thm 3.2 (|K|<=2 + Arbitrary-Digon HDLottery_{{-v}} Upgrade): "
          f"|K|=1 ({tested_k1}), |K|=2 ori ({tested_k2_ori}), |K|=2 digon ({tested_k2_dig}) ALL PASS (exact Fraction).")

    bip_cnt = 0
    while bip_cnt < 100:
        n = rng.randint(2, 10)
        s = rng.randint(1, n - 1)
        A = (1 << s) - 1
        B = ((1 << n) - 1) ^ A
        adj = [0] * n
        for u in range(s):
            for v in range(s, n):
                if rng.random() < 0.5: adj[u] |= (1 << v)
                if rng.random() < 0.5: adj[v] |= (1 << u)
        if not is_source_free(n, adj):
            continue
        verify_full_hdlottery(n, adj, [(A, Fraction(1, 2)), (B, Fraction(1, 2))])
        bip_cnt += 1

    # D4 2-OKP precision catch: 0->1, 0->2, 1->2, 2->3, 3->0
    d4_adj = [(1 << 1) | (1 << 2), (1 << 2), (1 << 3), (1 << 0)]
    assert is_source_free(4, d4_adj)
    assert is_okp(4, d4_adj, 0b0011) and is_okp(4, d4_adj, 0b1100)
    d4_qks = all_qks(4, d4_adj)
    assert set(d4_qks) == {0b0001, 0b1010, 0b1000}
    assert all(not ((q >> 2) & 1) for q in d4_qks)
    assert n_minus_vertex(4, d4_adj, 3) == (1 << 2)
    for i in range(len(d4_qks)):
        for j in range(i + 1, len(d4_qks)):
            if (d4_qks[i] & d4_qks[j]) == 0:
                val_v3 = sum(
                    Fraction(1, 2) * (Fraction(1, 2) if ((q >> 3) & 1) else (Fraction(1) if ((n_plus(d4_adj, q) >> 3) & 1) else Fraction(0)))
                    for q in (d4_qks[i], d4_qks[j])
                )
                assert val_v3 <= Fraction(1, 4)
    verify_hdlottery_minus_v(4, d4_adj, [(0b1010, Fraction(1, 2)), (0b1000, Fraction(1, 2))], 3)
    verify_jss_distribution(4, d4_adj, [(0b0001, Fraction(1, 2)), (0b1010, Fraction(1, 2))])
    verify_hdlottery_minus_v(4, d4_adj, [(0b0001, Fraction(1, 2)), (0b1010, Fraction(1, 2))], 2)

    okp1_cnt = 0
    for m in range(1, 5):
        n = 2 * m + 1
        adj = [0] * n
        for i in range(n):
            adj[i] = (1 << ((i + 1) % n)) | (1 << ((i - 1) % n))
        N, badj, _, base = blowup_vertex_with_ck(n, adj, 0, 1)
        W1 = ((1 << (n - 1)) - 1) | (1 << base) | (1 << (base + 1))
        W2 = 1 << (base + 2)
        assert is_okp(N, badj, W1) and is_okp(N, badj, W2)
        qks = all_qks(n, adj)
        oks = [q for q in qks if is_out_kernel(n, adj, q)]
        dist = [(q, Fraction(1, len(oks))) for q in oks]
        verify_full_hdlottery(n, adj, dist)
        okp1_cnt += 1
    print(f"  [PASS] 1.3 HDLottery_{{-v}} Closures: Bipartite ({bip_cnt}/100 full HDLottery), "
          f"1-OKP ({okp1_cnt} bidirected odd cycles + 2-OKP blow-up), Z_0 & D4 2-OKP catch PASS.")


# ---------------------------------------------------------------------------
# Suite 2: Kernel-Perfect CL & Universal |K|=3 Kernel Theorem
# ---------------------------------------------------------------------------

def run_suite_2():
    print("=== Suite 2: Kernel-Perfect CL & Universal |K|=3 Kernel Theorem ===")
    rng = random.Random(19702)

    non_okp = []
    arcs3 = [(u, v) for u in range(3) for v in range(3) if u != v]
    for bits in range(1 << 6):
        adj = [0, 0, 0]
        for idx, (u, v) in enumerate(arcs3):
            if (bits >> idx) & 1:
                adj[u] |= (1 << v)
        if not is_okp(3, adj, 0b111):
            non_okp.append(adj)
    assert len(non_okp) == 2
    assert set(tuple(a) for a in non_okp) == {(0b010, 0b100, 0b001), (0b100, 0b001, 0b010)}
    print("  [PASS] 2.1 Exhaustive 3-vertex OKP classification: 62/64 OKP; ONLY 2 non-OKP are the 2 orientations of pure C_3.")

    kpcl_cnt = 0
    for trial in range(500):
        n = rng.randint(4, 9)
        adj = [0] * n
        p = rng.uniform(0.15, 0.7)
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    adj[u] |= (1 << v)
        h_size = 3 if trial % 2 == 0 else min(4, n)
        verts = rng.sample(range(n), h_size)
        H = 0
        for u in verts:
            H |= (1 << u)
        if not is_okp(n, adj, H):
            for i in range(len(verts)):
                for j in range(i):
                    adj[verts[i]] &= ~(1 << verts[j])
            assert is_okp(n, adj, H)
        kernel_perfect_cl(n, adj, H)
        kpcl_cnt += 1
    print(f"  [PASS] 2.2 Kernel-Perfect Chvatal-Lovasz Lemma: {kpcl_cnt}/500 PASS.")

    counts = {"case1_disj_K": 0, "case2_3a": 0, "case2_3b": 0}
    total_k3 = 0
    for mode in ("ori", "digon", "adv_c3"):
        target = 500 if mode != "adv_c3" else 1000
        cnt = 0
        while cnt < target:
            n = rng.randint(6, 10)
            adj = [0] * n
            K_mask = 0b111
            if mode == "adv_c3":
                adj[3] |= (1 << 0) | (1 << 4)
                adj[4] |= (1 << 1) | (1 << 5)
                adj[5] |= (1 << 2) | (1 << 3)
                if cnt % 4 == 0:
                    adj[2] |= (1 << 3)
                    adj[0] |= (1 << 4)
                    adj[1] |= (1 << 5)
                    for u in range(6, n):
                        c = rng.randint(1, 7)
                        if c & 1: adj[0] |= (1 << u)
                        if c & 2: adj[1] |= (1 << u)
                        if c & 4: adj[2] |= (1 << u)
                else:
                    for u in range(3, n):
                        c = rng.randint(1, 7)
                        if c & 1: adj[0] |= (1 << u)
                        if c & 2: adj[1] |= (1 << u)
                        if c & 4: adj[2] |= (1 << u)
                p = rng.uniform(0.15, 0.65)
                for u in range(3, n):
                    for v in range(6, n):
                        if u == v: continue
                        if rng.random() < p: adj[u] |= (1 << v)
                        if rng.random() < p: adj[v] |= (1 << u)
            else:
                for u in range(3, n):
                    c = rng.randint(1, 7)
                    if c & 1: adj[0] |= (1 << u)
                    if c & 2: adj[1] |= (1 << u)
                    if c & 4: adj[2] |= (1 << u)
                p = rng.uniform(0.15, 0.65)
                for u in range(n):
                    for v in range(u + 1, n):
                        if u < 3 and v < 3: continue
                        if mode == "ori":
                            if u < 3:
                                if not ((adj[u] >> v) & 1) and rng.random() < p:
                                    adj[v] |= (1 << u)
                            else:
                                r = rng.random()
                                if r < p * 0.5: adj[u] |= (1 << v)
                                elif r < p: adj[v] |= (1 << u)
                        else:
                            if rng.random() < p: adj[u] |= (1 << v)
                            if rng.random() < p: adj[v] |= (1 << u)
                for k in range(3):
                    if n_minus_vertex(n, adj, k) == 0:
                        cands = [u for u in range(3, n) if mode == "digon" or not ((adj[k] >> u) & 1)]
                        if not cands: continue
                        adj[rng.choice(cands)] |= (1 << k)
            if not is_source_free(n, adj) or not is_out_kernel(n, adj, K_mask):
                continue
            label, Q1, Q2, Q_single = k3_strong_p_constructive(n, adj, K_mask)
            counts[label] += 1
            dist = [(Q1, Fraction(1, 2)), (Q2, Fraction(1, 2))]
            verify_jss_distribution(n, adj, dist)
            for v in range(3, n):
                verify_hdlottery_minus_v(n, adj, dist, v)
            if Q_single is not None:
                for qk_i in Q_single:
                    ki = ((qk_i & K_mask) & -(qk_i & K_mask)).bit_length() - 1
                    verify_hdlottery_minus_v(n, adj, [(K_mask, Fraction(1, 2)), (qk_i, Fraction(1, 2))], ki)
            cnt += 1
            total_k3 += 1
    assert counts["case2_3a"] > 0 and counts["case2_3b"] > 0
    print(f"  [PASS] 2.3 Universal |K|=3 Kernel Theorem: {total_k3}/2000 PASS "
          f"(case1_disj_K={counts['case1_disj_K']}, case2_3a={counts['case2_3a']}, case2_3b={counts['case2_3b']}; "
          f"all Strong P, JSS, HDLottery_{{-v}} for v notin K & Case-2 v in K).")


# ---------------------------------------------------------------------------
# Suite 3: Broad Universal Closures for HDLottery_{-v}(S)
# ---------------------------------------------------------------------------

def run_suite_3():
    print("=== Suite 3: Broad Universal Closures for HDLottery_{-v}(S) ===")
    rng = random.Random(19703)

    p7_adj = [0] * 7
    for i in range(7):
        for d in (1, 2, 4):
            p7_adj[i] |= (1 << ((i + d) % 7))
    dist_p7 = semicomplete_full_hdlottery(7, p7_adj)
    verify_full_hdlottery(7, p7_adj, dist_p7)

    sc_cnt = 0
    while sc_cnt < 100:
        n = rng.randint(2, 8)
        adj = [0] * n
        p_dig = rng.uniform(0.0, 0.4)
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.5: adj[u] |= (1 << v)
                else: adj[v] |= (1 << u)
                if rng.random() < p_dig:
                    adj[u] |= (1 << v); adj[v] |= (1 << u)
        if not is_source_free(n, adj):
            continue
        dist = semicomplete_full_hdlottery(n, adj)
        verify_full_hdlottery(n, adj, dist)
        sc_cnt += 1
    print(f"  [PASS] 3.1 Semicomplete FULL HDLottery (arb digons): Paley_7 + {sc_cnt}/100 PASS (exact Fraction).")

    qt_cnt = 0
    for trial in range(50):
        m = rng.randint(2, 5)
        while True:
            t_adj = [0] * m
            for u in range(m):
                for v in range(u + 1, m):
                    if rng.random() < 0.5: t_adj[u] |= (1 << v)
                    else: t_adj[v] |= (1 << u)
                    if rng.random() < 0.25:
                        t_adj[u] |= (1 << v); t_adj[v] |= (1 << u)
            if is_source_free(m, t_adj):
                break
        t_dist = semicomplete_full_hdlottery(m, t_adj)
        fibres = []
        fibre_dists = []
        offset = 0
        for i in range(m):
            ftype = rng.choice(["I1", "I2", "I3", "K2dig", "C3"]) if trial >= 20 else rng.choice(["I1", "I2", "I3"])
            if ftype.startswith("I"):
                sz = int(ftype[1])
                f_adj = [0] * sz
                f_dist = [((1 << sz) - 1, Fraction(1))]
            elif ftype == "K2dig":
                sz = 2
                f_adj = [0b10, 0b01]
                f_dist = [(0b01, Fraction(1, 2)), (0b10, Fraction(1, 2))]
            else:
                sz = 3
                f_adj = [0b010, 0b100, 0b001]
                f_dist = [(0b001, Fraction(1, 3)), (0b010, Fraction(1, 3)), (0b100, Fraction(1, 3))]
            fibres.append((offset, sz, f_adj))
            fibre_dists.append(f_dist)
            offset += sz
        N = offset
        D_adj = [0] * N
        for i, (off_i, sz_i, f_adj) in enumerate(fibres):
            for u in range(sz_i):
                for v in range(sz_i):
                    if (f_adj[u] >> v) & 1:
                        D_adj[off_i + u] |= (1 << (off_i + v))
            for j, (off_j, sz_j, _) in enumerate(fibres):
                if (t_adj[i] >> j) & 1:
                    mask_j = ((1 << sz_j) - 1) << off_j
                    for u in range(sz_i):
                        D_adj[off_i + u] |= mask_j
        D_dist = []
        for q_t, p_t in t_dist:
            i = (q_t & -q_t).bit_length() - 1
            off_i = fibres[i][0]
            for q_f, p_f in fibre_dists[i]:
                D_dist.append((q_f << off_i, p_t * p_f))
        verify_full_hdlottery(N, D_adj, D_dist)
        qt_cnt += 1
    print(f"  [PASS] 3.2 Extended Semicomplete & Quasi-Transitive FULL HDLottery: {qt_cnt}/50 PASS (exact Fraction).")

    blow_cnt = 0
    for k in (1, 2, 3):
        d4_adj = [(1 << 1) | (1 << 2), (1 << 2), (1 << 3), (1 << 0)]
        N, badj, old_to_new, base = blowup_vertex_with_ck(4, d4_adj, 3, k)
        sz = 2 * k + 1
        lifted = []
        for i in range(sz):
            lifted.append(((1 << old_to_new[1]) | (1 << (base + i)), Fraction(1, 2 * sz)))
            lifted.append(((1 << (base + i)), Fraction(1, 2 * sz)))
        verify_jss_distribution(N, badj, lifted)
        blow_cnt += 1

    a2_inv_cnt = 0
    a2_exact_cnt = 0
    while a2_inv_cnt < 100:
        n = rng.randint(4, 7)
        adj = [0] * n
        c1 = rng.randint(1, n - 1)
        p_dig = rng.uniform(0.0, 0.25)
        p_cross = rng.uniform(0.3, 0.85)
        for u in range(n):
            for v in range(u + 1, n):
                same = (u < c1 and v < c1) or (u >= c1 and v >= c1)
                if same or rng.random() < p_cross:
                    if rng.random() < 0.5: adj[u] |= (1 << v)
                    else: adj[v] |= (1 << u)
                    if rng.random() < p_dig:
                        adj[u] |= (1 << v); adj[v] |= (1 << u)
        if not is_source_free(n, adj):
            continue
        kings = [u for u in range(n) if is_qk(n, adj, 1 << u)]
        if n - len(kings) > 2 or not kings:
            continue
        v = rng.choice(kings)
        N, badj, _, _ = blowup_vertex_with_ck(n, adj, v, 1)
        bkings = [u for u in range(N) if is_qk(N, badj, 1 << u)]
        assert N - len(bkings) == n - len(kings) <= 2
        a2_inv_cnt += 1
        if a2_exact_cnt < 40:
            qks = all_qks(n, adj)
            for u in range(n):
                mat = []
                for w in range(n):
                    bit = 1 << w
                    if w == u:
                        mat.append([
                            Fraction(1, 2) if (q & bit) else (Fraction(1) if (n_plus(adj, q) & bit) else Fraction(0))
                            for q in qks
                        ])
                    else:
                        mat.append([Fraction(0) if (q & bit) else Fraction(1) for q in qks])
                        mat.append([Fraction(1) if (n_plus_closed(adj, q) & bit) else Fraction(0) for q in qks])
                t_opt, p_vec = solve_maximin_exact(mat)
                assert t_opt >= Fraction(1, 2), f"alpha<=2 |B|<=2 failed HDLottery_{{-{u}}}: {t_opt}"
                dist = [(qks[j], p_vec[j]) for j in range(len(qks)) if p_vec[j] > 0]
                verify_hdlottery_minus_v(n, adj, dist, u)
            a2_exact_cnt += 1
    print(f"  [PASS] 3.3 Blow-Up Equivalence ({blow_cnt}/3 D4[3<-C_{{2k+1}}] exact) & "
          f"alpha<=2 |V\\K|<=2 ({a2_inv_cnt}/100 king blow-up invariance, {a2_exact_cnt}/40 all-vertex exact Fraction LP).")


if __name__ == "__main__":
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL 3 EXACT SUITES PASSED (100% exact integer/Fraction verification).")
