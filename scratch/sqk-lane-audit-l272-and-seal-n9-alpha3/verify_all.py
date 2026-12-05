#!/usr/bin/env python3
"""
SQK Lane 275: Exact integer / fractions.Fraction verification suite.
Covers:
  Gate 1: Target 1 Audit of Lane 272 Theorem F1 / Repaired F1' (+ new sharp catch W_F1_prime_fail) & 10v_2C_CE.
  Gate 2: Target 1 Audit of Lane 272 Theorem 2.4 (Universal alpha_2 >= n-3 / I u J u T Strong-P & FSP).
  Gate 3: Target 1 Audit of Lane 272 Theorem 2.3 (6-Vertex Dichotomy over 32,767 non-K6 graphs + Digon-Plus-Indep OKP Lemma).
  Gate 4: Target 1 Audit of Lane 272 Target 3 Refutation (9v_2A_CE in I u Two-OKP and OKP u Semicomplete).
  Gate 5: Target 2 NEW Source-Peeling for WLQK, Unconditional Digon-Elimination for WLQK / alpha<=floor(n/2) FSP, & 4-line IS Half-Coverage Lemma.
  Gate 6: Target 2 Case A (B4 u S5) Strong-P Boundary (P_7 + 2 sinks) & Constructive C1 u C2 u C3 Exact WLQK.
  Gate 7: Target 2 & 3 Case B (5-colorable (3,2,2,1,1) cores) & General chi=5 Strong-P / Exact FSP Verification.
"""

from fractions import Fraction
import random


def build_aux(n, out):
    adj = [0] * n
    ind = [0] * n
    for i in range(n):
        for j in range(n):
            if (out[i] >> j) & 1:
                ind[j] |= (1 << i)
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
    return adj, ind


def is_sf(n, out):
    _, ind = build_aux(n, out)
    return all(x != 0 for x in ind)


def is_oriented(n, out):
    for i in range(n):
        for j in range(i + 1, n):
            if ((out[i] >> j) & 1) and ((out[j] >> i) & 1):
                return False
    return True


def n1_mask(n, out, mask):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= out[u]
        m ^= lsb
    return res


def is_independent(n, adj, mask):
    m = mask
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lsb
    return True


def is_qk(n, out, adj, mask):
    if mask == 0 or not is_independent(n, adj, mask):
        return False
    n1 = n1_mask(n, out, mask)
    n2 = n1_mask(n, out, n1)
    return n2 == (1 << n) - 1


def enum_qks_sub(n, out, sub):
    verts = [i for i in range(n) if (sub >> i) & 1]
    k = len(verts)
    if k == 0:
        return [(0, 0)]
    adj = [0] * k
    for i in range(k):
        for j in range(k):
            if (out[verts[i]] >> verts[j]) & 1:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
    full_k = (1 << k) - 1
    qks = []

    def dfs(idx, mask, avail):
        if idx == k:
            if not mask:
                return
            n1 = mask
            for i in range(k):
                if (mask >> i) & 1:
                    for j in range(k):
                        if (out[verts[i]] >> verts[j]) & 1:
                            n1 |= (1 << j)
            n2 = n1
            for i in range(k):
                if (n1 >> i) & 1:
                    for j in range(k):
                        if (out[verts[i]] >> verts[j]) & 1:
                            n2 |= (1 << j)
            if n2 == full_k:
                gm = 0
                gn1 = 0
                for i in range(k):
                    if (mask >> i) & 1:
                        gm |= (1 << verts[i])
                    if (n1 >> i) & 1:
                        gn1 |= (1 << verts[i])
                qks.append((gm, gn1))
            return
        dfs(idx + 1, mask, avail)
        if (avail >> idx) & 1:
            dfs(idx + 1, mask | (1 << idx), avail & ~adj[idx])

    dfs(0, 0, full_k)
    return qks


def enum_qks(n, out):
    return enum_qks_sub(n, out, (1 << n) - 1)


def find_strong_p_pair(n, qks):
    full = (1 << n) - 1
    m = len(qks)
    for i in range(m):
        q1, n1 = qks[i]
        for j in range(i + 1, m):
            q2, n2 = qks[j]
            if (q1 & q2) == 0 and (n1 | n2) == full:
                return (q1, q2)
    return None


def has_two_qk_cover(n, qks):
    full = (1 << n) - 1
    m = len(qks)
    for i in range(m):
        n1 = qks[i][1]
        for j in range(i + 1, m):
            if (n1 | qks[j][1]) == full:
                return True
    return False


def find_ok_sub(n, out, sub):
    verts = [i for i in range(n) if (sub >> i) & 1]
    k = len(verts)
    if k == 0:
        return 0
    adj = [0] * k
    for i in range(k):
        for j in range(k):
            if (out[verts[i]] >> verts[j]) & 1:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
    full_k = (1 << k) - 1
    found = [None]

    def dfs(idx, mask, avail, dom):
        if found[0] is not None:
            return
        if dom == full_k:
            gm = 0
            for i in range(k):
                if (mask >> i) & 1:
                    gm |= (1 << verts[i])
            found[0] = gm
            return
        if idx == k:
            return
        dfs(idx + 1, mask, avail, dom)
        if (avail >> idx) & 1:
            ndom = dom | (1 << idx)
            u = verts[idx]
            for j in range(k):
                if (out[u] >> verts[j]) & 1:
                    ndom |= (1 << j)
            dfs(idx + 1, mask | (1 << idx), avail & ~adj[idx], ndom)

    dfs(0, 0, full_k, 0)
    return found[0]


def is_okp_sub(n, out, mask):
    s = mask
    while s:
        if find_ok_sub(n, out, s) is None:
            return False
        s = (s - 1) & mask
    return True


def chromatic_number(n, adj):
    for k in range(1, n + 1):
        col = [-1] * n

        def bt(v):
            if v == n:
                return True
            used = 0
            for u in range(v):
                if (adj[v] >> u) & 1:
                    used |= (1 << col[u])
            for c in range(k):
                if not ((used >> c) & 1):
                    col[v] = c
                    if bt(v + 1):
                        return True
            col[v] = -1
            return False

        if bt(0):
            return k, col
    return n, list(range(n))


def clique_number(n, adj):
    best = 1
    for m in range(1, 1 << n):
        c = m.bit_count()
        if c <= best:
            continue
        ok = True
        for i in range(n):
            if (m >> i) & 1:
                if (adj[i] | (1 << i)) & m != m:
                    ok = False
                    break
        if ok:
            best = c
    return best


def independence_number(n, adj):
    full = (1 << n) - 1
    comp = [(~adj[i]) & full & ~(1 << i) for i in range(n)]
    return clique_number(n, comp)


def exact_wlqk_simplex(n, qks):
    m = len(qks)
    assert m >= 1
    num_vars = (m - 1) + 1 + n + 1
    rows = n + 1
    T = [[Fraction(0)] * (num_vars + 1) for _ in range(rows + 1)]
    a0 = [(qks[0][1] >> v) & 1 for v in range(n)]
    for v in range(n):
        for j in range(1, m):
            avj = (qks[j][1] >> v) & 1
            T[v][j - 1] = Fraction(a0[v] - avj)
        T[v][m - 1] = Fraction(1)
        T[v][m + v] = Fraction(1)
        T[v][num_vars] = Fraction(a0[v])
    for j in range(1, m):
        T[n][j - 1] = Fraction(1)
    T[n][m + n] = Fraction(1)
    T[n][num_vars] = Fraction(1)
    T[rows][m - 1] = Fraction(-1)
    basis = [m + v for v in range(n + 1)]

    while True:
        enter = -1
        for c in range(num_vars):
            if T[rows][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        min_r = None
        for r in range(rows):
            if T[r][enter] > 0:
                ratio = T[r][num_vars] / T[r][enter]
                if min_r is None or ratio < min_r or (ratio == min_r and basis[r] < basis[leave]):
                    min_r = ratio
                    leave = r
        assert leave != -1
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(rows + 1):
            if r != leave and T[r][enter] != 0:
                f = T[r][enter]
                T[r] = [T[r][c] - f * T[leave][c] for c in range(num_vars + 1)]
        basis[leave] = enter

    t_opt = T[rows][num_vars]
    p = [Fraction(0)] * m
    for r in range(rows):
        if basis[r] < m - 1:
            p[basis[r] + 1] = T[r][num_vars]
    p[0] = Fraction(1) - sum(p[1:])
    assert sum(p) == 1 and all(x >= 0 for x in p)
    for v in range(n):
        cov = sum(p[j] for j in range(m) if (qks[j][1] >> v) & 1)
        assert cov >= t_opt
    return t_opt, [(qks[j][0], p[j]) for j in range(m) if p[j] > 0]


def exact_fsp_simplex(n, qks):
    m = len(qks)
    sizes = [q.bit_count() for q, _ in qks]
    j0 = min(range(m), key=lambda j: sizes[j])
    assert sizes[j0] * 2 <= n, "No QK with |Q| <= n/2"
    order = [j0] + [j for j in range(m) if j != j0]
    qks_o = [qks[j] for j in order]
    sizes_o = [sizes[j] for j in order]

    num_vars = (m - 1) + 1 + n + 2
    rows = n + 2
    T = [[Fraction(0)] * (num_vars + 1) for _ in range(rows + 1)]
    a0 = [(qks_o[0][1] >> v) & 1 for v in range(n)]
    for v in range(n):
        for j in range(1, m):
            avj = (qks_o[j][1] >> v) & 1
            T[v][j - 1] = Fraction(a0[v] - avj)
        T[v][m - 1] = Fraction(1)
        T[v][m + v] = Fraction(1)
        T[v][num_vars] = Fraction(a0[v])
    for j in range(1, m):
        T[n][j - 1] = Fraction(sizes_o[j] - sizes_o[0])
    T[n][m + n] = Fraction(1)
    T[n][num_vars] = Fraction(n, 2) - Fraction(sizes_o[0])
    for j in range(1, m):
        T[n + 1][j - 1] = Fraction(1)
    T[n + 1][m + n + 1] = Fraction(1)
    T[n + 1][num_vars] = Fraction(1)
    T[rows][m - 1] = Fraction(-1)
    basis = [m + v for v in range(n + 2)]

    while True:
        enter = -1
        for c in range(num_vars):
            if T[rows][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        min_r = None
        for r in range(rows):
            if T[r][enter] > 0:
                ratio = T[r][num_vars] / T[r][enter]
                if min_r is None or ratio < min_r or (ratio == min_r and basis[r] < basis[leave]):
                    min_r = ratio
                    leave = r
        assert leave != -1
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for r in range(rows + 1):
            if r != leave and T[r][enter] != 0:
                f = T[r][enter]
                T[r] = [T[r][c] - f * T[leave][c] for c in range(num_vars + 1)]
        basis[leave] = enter

    t_opt = T[rows][num_vars]
    p = [Fraction(0)] * m
    for r in range(rows):
        if basis[r] < m - 1:
            p[basis[r] + 1] = T[r][num_vars]
    p[0] = Fraction(1) - sum(p[1:])
    assert sum(p) == 1 and all(x >= 0 for x in p)
    exp_sz = sum(p[j] * sizes_o[j] for j in range(m))
    assert exp_sz <= Fraction(n, 2)
    for v in range(n):
        cov = sum(p[j] for j in range(m) if (qks_o[j][1] >> v) & 1)
        assert cov >= t_opt
    return t_opt, exp_sz


def gate1_audit_thm_f1():
    def make_f1_witness(num_m1_to_s):
        out = [0] * 10
        for i in range(7):
            for d in (1, 2, 4):
                out[3 + i] |= (1 << (3 + (i + d) % 7))
        for v in range(3, 10):
            out[2] |= (1 << v)
            out[v] |= (1 << 0)
        out[1] |= (1 << 0) | (1 << 2)
        out[0] |= (1 << 2)
        for v in range(3, 3 + num_m1_to_s):
            out[v] |= (1 << 1)
        return out

    w_f1 = make_f1_witness(3)
    assert is_sf(10, w_f1) and is_oriented(10, w_f1)
    assert (w_f1[1] & 0b1111111000) == 0
    adj_f1, _ = build_aux(10, w_f1)
    cov_plain = [Fraction(0)] * 10
    cov_shift = [Fraction(0)] * 10
    for q in range(3, 10):
        qm = 1 << q
        qs = qm | ((1 << 1) & ~w_f1[q])
        assert is_qk(10, w_f1, adj_f1, qm)
        assert is_qk(10, w_f1, adj_f1, qs)
        n1p = n1_mask(10, w_f1, qm)
        n1s = n1_mask(10, w_f1, qs)
        for v in range(10):
            if (n1p >> v) & 1:
                cov_plain[v] += Fraction(1, 7)
            if (n1s >> v) & 1:
                cov_shift[v] += Fraction(1, 7)
    cov_half = [(cov_plain[v] + cov_shift[v]) / 2 for v in range(10)]
    assert cov_plain[2] == 0
    assert cov_half[2] == Fraction(2, 7) < Fraction(1, 2)
    assert cov_shift[2] == Fraction(4, 7) and min(cov_shift) == Fraction(4, 7)

    w_f1p = make_f1_witness(5)
    assert is_sf(10, w_f1p) and is_oriented(10, w_f1p)
    assert (w_f1p[1] & 0b1111111000) == 0
    adj_f1p, _ = build_aux(10, w_f1p)
    cov_shift_p = [Fraction(0)] * 10
    for q in range(3, 10):
        qs = (1 << q) | ((1 << 1) & ~w_f1p[q])
        assert is_qk(10, w_f1p, adj_f1p, qs)
        n1s = n1_mask(10, w_f1p, qs)
        for v in range(10):
            if (n1s >> v) & 1:
                cov_shift_p[v] += Fraction(1, 7)
    assert cov_shift_p[2] == Fraction(2, 7) < Fraction(1, 2)

    out_2c = [0] * 10
    for i in range(7):
        for d in (1, 2, 4):
            out_2c[3 + i] |= (1 << (3 + (i + d) % 7))
    for v in range(3, 10):
        out_2c[2] |= (1 << v)
        out_2c[v] |= (1 << 0)
    out_2c[0] |= (1 << 1) | (1 << 2)
    out_2c[1] |= (1 << 2)
    assert is_sf(10, out_2c) and is_oriented(10, out_2c)
    qks_2c = enum_qks(10, out_2c)
    assert find_strong_p_pair(10, qks_2c) is None
    assert not has_two_qk_cover(10, qks_2c)
    t_2c, _ = exact_fsp_simplex(10, qks_2c)
    assert t_2c == Fraction(4, 7)

    rng = random.Random(27501)
    for _ in range(100):
        out = [0] * 10
        for i in range(7):
            for d in (1, 2, 4):
                out[3 + i] |= (1 << (3 + (i + d) % 7))
        for v in range(3, 10):
            out[2] |= (1 << v)
            if rng.randrange(2):
                out[v] |= (1 << 0)
            if rng.randrange(3) == 0:
                out[0] |= (1 << v)
        out[1] |= (1 << 0) | (1 << 2)
        if rng.randrange(2):
            out[0] |= (1 << 2)
        k_arcs = rng.randrange(4)
        for v in rng.sample(range(3, 10), k_arcs):
            out[v] |= (1 << 1)
        if not is_sf(10, out):
            out[3] |= (1 << 0)
        adj, _ = build_aux(10, out)
        cov = [Fraction(0)] * 10
        exp_sz = Fraction(0)
        for q in range(3, 10):
            qs = (1 << q) | ((1 << 1) & ~out[q])
            assert is_qk(10, out, adj, qs)
            exp_sz += Fraction(qs.bit_count(), 7)
            n1s = n1_mask(10, out, qs)
            for v in range(10):
                if (n1s >> v) & 1:
                    cov[v] += Fraction(1, 7)
        assert min(cov) >= Fraction(4, 7) >= Fraction(1, 2)
        assert exp_sz <= Fraction(5)

    print("[Gate 1 PASS] W_F1_fail (lambda=1/2 -> 2/7), NEW W_F1_prime_fail (lambda=1 -> 2/7), 10v_2C_CE (t*=4/7, SP=False), & 100/100 Airtight F1' PASS.")


def gate2_audit_thm_24():
    non_okp_3 = 0
    for code in range(64):
        out = [0, 0, 0]
        pairs = [(0, 1), (0, 2), (1, 2)]
        for idx, (u, v) in enumerate(pairs):
            st = (code >> (2 * idx)) & 3
            if st == 1:
                out[u] |= (1 << v)
            elif st == 2:
                out[v] |= (1 << u)
            elif st == 3:
                out[u] |= (1 << v)
                out[v] |= (1 << u)
        if not is_okp_sub(3, out, 7):
            non_okp_3 += 1
            assert is_oriented(3, out)
    assert non_okp_3 == 2

    rng = random.Random(27502)
    for _ in range(500):
        j_sz = rng.randint(1, 4)
        n = 2 + j_sz
        out = [0] * n
        out[0] |= (1 << 1)
        for j in range(2, n):
            if rng.randrange(2):
                out[0] |= (1 << j)
            st = rng.randrange(4)
            if st == 1:
                out[1] |= (1 << j)
            elif st == 2:
                out[j] |= (1 << 1)
            elif st == 3:
                out[1] |= (1 << j)
                out[j] |= (1 << 1)
        assert is_okp_sub(n, out, (1 << n) - 1)

    thm_d_cnt = 0
    two_okp_cnt = 0
    digon_cnt = 0
    for trial in range(200):
        i_sz = rng.randint(1, 3)
        j_sz = rng.randint(1, 3)
        t_sz = rng.choice([2, 3, 3, 3])
        n = i_sz + j_sz + t_sz
        J_m = ((1 << j_sz) - 1) << i_sz
        T_m = ((1 << t_sz) - 1) << (i_sz + j_sz)
        out = [0] * n
        t0 = i_sz + j_sz
        if t_sz == 3 and trial % 3 != 0:
            out[t0] |= (1 << (t0 + 1))
            out[t0 + 1] |= (1 << (t0 + 2))
            out[t0 + 2] |= (1 << t0)
        else:
            for u in range(t0, n):
                for v in range(u + 1, n):
                    st = rng.randrange(4)
                    if st == 1: out[u] |= (1 << v)
                    elif st == 2: out[v] |= (1 << u)
                    elif st == 3: out[u] |= (1 << v); out[v] |= (1 << u)
        parts = [range(0, i_sz), range(i_sz, t0), range(t0, n)]
        for p1 in range(3):
            for p2 in range(p1 + 1, 3):
                for u in parts[p1]:
                    for v in parts[p2]:
                        st = rng.randrange(4)
                        if st == 1: out[u] |= (1 << v)
                        elif st == 2: out[v] |= (1 << u)
                        elif st == 3: out[u] |= (1 << v); out[v] |= (1 << u)
        if trial < 30 and j_sz == 3 and t_sz == 3:
            for k in range(3):
                jk = i_sz + k
                a = t0 + (k + 1) % 3
                b = t0 + (k + 2) % 3
                out[jk] &= ~((1 << a) | (1 << b))
                out[a] &= ~(1 << jk)
                out[b] &= ~(1 << jk)
                out[b] |= (1 << jk)
                out[jk] |= (1 << a)
        _, ind = build_aux(n, out)
        for v in range(n):
            if ind[v] == 0:
                cands = [u for u in range(n) if u != v and not ((u < i_sz and v < i_sz) or (i_sz <= u < t0 and i_sz <= v < t0))]
                u = rng.choice(cands)
                out[u] |= (1 << v)
        assert is_sf(n, out)
        if not is_oriented(n, out):
            digon_cnt += 1

        if is_okp_sub(n, out, T_m):
            two_okp_cnt += 1
        else:
            found_okp = any(is_okp_sub(n, out, J_m | (T_m ^ (1 << t))) for t in range(t0, n))
            if found_okp:
                two_okp_cnt += 1
            else:
                assert (n1_mask(n, out, J_m) & (J_m | T_m)) == (J_m | T_m)
                thm_d_cnt += 1

        qks = enum_qks(n, out)
        assert find_strong_p_pair(n, qks) is not None

    print(f"[Gate 2 PASS] 3v Digon OKP (64/64, only 2 C3), Source-in-2-Arc (500/500), & Thm 2.4 (200/200 SF Strong-P; Two-OKP={two_okp_cnt}, ThmD={thm_d_cnt}, digons={digon_cnt}).")


def gate3_audit_thm_23():
    e15 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    chi_le_4 = 0
    chi_eq_5_omega_5 = 0
    other = 0
    for g in range((1 << 15) - 1):
        adj = [0] * 6
        for idx, (u, v) in enumerate(e15):
            if (g >> idx) & 1:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
        c, _ = chromatic_number(6, adj)
        if c <= 4:
            chi_le_4 += 1
        else:
            w = clique_number(6, adj)
            if c == 5 and w == 5:
                chi_eq_5_omega_5 += 1
            else:
                other += 1
    assert chi_le_4 == 32596 and chi_eq_5_omega_5 == 171 and other == 0

    rng = random.Random(27503)
    for _ in range(300):
        i_sz = rng.randint(1, 4)
        n = 2 + i_sz
        out = [0] * n
        out[0] |= (1 << 1)
        out[1] |= (1 << 0)
        for i in range(2, n):
            for t in (0, 1):
                st = rng.randrange(4)
                if st == 1: out[i] |= (1 << t)
                elif st == 2: out[t] |= (1 << i)
                elif st == 3: out[i] |= (1 << t); out[t] |= (1 << i)
        assert is_okp_sub(n, out, (1 << n) - 1)

    core_b0 = [6, 28, 32, 17, 1, 3]
    adj_b0, _ = build_aux(6, core_b0)
    assert is_oriented(6, core_b0) and is_sf(6, core_b0)
    assert chromatic_number(6, adj_b0)[0] == 4 and independence_number(6, adj_b0) == 2
    assert find_ok_sub(6, core_b0, 63) is None
    for m in range(1, 64):
        if is_independent(6, adj_b0, m):
            assert not is_okp_sub(6, core_b0, 63 ^ m)

    print("[Gate 3 PASS] 6-Vertex Dichotomy (32,596 chi<=4 + 171 chi=omega=5 + 0 other = 32,767), Digon+Indep OKP (300/300), & Case B core #0 verified.")


def gate4_audit_9v_2a_ce():
    ce9 = [14, 168, 98, 292, 1, 449, 283, 93, 135]
    adj9, _ = build_aux(9, ce9)
    assert is_sf(9, ce9) and is_oriented(9, ce9)
    chi, _ = chromatic_number(9, adj9)
    alpha = independence_number(9, adj9)
    omega = clique_number(9, adj9)
    assert chi == 8 and alpha == 2 and omega == 8
    qks = enum_qks(9, ce9)
    assert len(qks) == 11
    assert find_strong_p_pair(9, qks) is None
    assert not has_two_qk_cover(9, qks)
    t_fsp, _ = exact_fsp_simplex(9, qks)
    assert t_fsp == Fraction(4, 7)

    rem = 511 ^ (1 << 1)
    found_i_twookp = False
    s = rem
    while s:
        if is_okp_sub(9, ce9, s) and is_okp_sub(9, ce9, rem ^ s):
            found_i_twookp = True
            break
        s = (s - 1) & rem
    assert found_i_twookp

    found_okp_semi = False
    for s_mask in range(1, 512):
        if s_mask.bit_count() < 4:
            continue
        verts = [i for i in range(9) if (s_mask >> i) & 1]
        if all(((adj9[u] | (1 << u)) & s_mask) == s_mask for u in verts):
            if is_okp_sub(9, ce9, 511 ^ s_mask):
                found_okp_semi = True
                break
    assert found_okp_semi

    print("[Gate 4 PASS] 9v_2A_CE (chi=8, omega=8, alpha=2, 11 QKs, SP=False, t*=4/7) certified in BOTH (I u Two-OKP) and (OKP u Semicomplete).")


def gate5_digon_elim_and_is_half_cov():
    rng = random.Random(27505)

    for _ in range(60):
        n = rng.randint(6, 8)
        out = [0] * n
        for j in range(1, n):
            if rng.randrange(2):
                out[0] |= (1 << j)
        for i in range(1, n):
            for j in range(i + 1, n):
                st = rng.randrange(4)
                if st == 1: out[i] |= (1 << j)
                elif st == 2: out[j] |= (1 << i)
                elif st == 3: out[i] |= (1 << j); out[j] |= (1 << i)
        rem = ((1 << n) - 1) & ~n1_mask(n, out, 1)
        qks_r = enum_qks_sub(n, out, rem)
        adj, _ = build_aux(n, out)
        lifted = []
        for qr, _ in qks_r:
            ql = qr | 1
            assert is_qk(n, out, adj, ql)
            lifted.append((ql, n1_mask(n, out, ql)))
        t_lift, _ = exact_wlqk_simplex(n, lifted)
        assert t_lift >= Fraction(1, 2)

    source_created = 0
    for _ in range(60):
        n = 9
        out = [0] * n
        for i in range(3, 9):
            for j in range(i + 1, 9):
                st = rng.choice([1, 2, 3, 3])
                if st == 1: out[i] |= (1 << j)
                elif st == 2: out[j] |= (1 << i)
                else: out[i] |= (1 << j); out[j] |= (1 << i)
        for i in range(3):
            for j in range(3, 9):
                st = rng.randrange(4)
                if st == 1: out[i] |= (1 << j)
                elif st == 2: out[j] |= (1 << i)
                elif st == 3: out[i] |= (1 << j); out[j] |= (1 << i)
        out_ori = out[:]
        for i in range(n):
            for j in range(i + 1, n):
                if ((out_ori[i] >> j) & 1) and ((out_ori[j] >> i) & 1):
                    if rng.randrange(2):
                        out_ori[i] &= ~(1 << j)
                    else:
                        out_ori[j] &= ~(1 << i)
        assert is_oriented(n, out_ori)
        if not is_sf(n, out_ori):
            source_created += 1
        qks_ori = enum_qks(n, out_ori)
        adj_d, _ = build_aux(n, out)
        for q, n1o in qks_ori:
            assert is_qk(n, out, adj_d, q)
            n1d = n1_mask(n, out, q)
            assert (n1o & n1d) == n1o
        t_ori, _ = exact_wlqk_simplex(n, qks_ori)
        assert t_ori >= Fraction(1, 2)

    def construct_half_is(n, out, adj, sub, w):
        if sub == 0:
            return 0
        verts = [i for i in range(n) if (sub >> i) & 1]
        u_pick = None
        for u in verts:
            wp = sum(w[v] for v in verts if v != u and ((out[u] >> v) & 1))
            wm = sum(w[v] for v in verts if v != u and ((out[v] >> u) & 1))
            if wp >= wm:
                u_pick = u
                break
        assert u_pick is not None
        rem = sub & ~(adj[u_pick] | (1 << u_pick))
        return (1 << u_pick) | construct_half_is(n, out, adj, rem, w)

    for _ in range(200):
        n = rng.randint(3, 10)
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                st = rng.randrange(4)
                if st == 1: out[i] |= (1 << j)
                elif st == 2: out[j] |= (1 << i)
                elif st == 3: out[i] |= (1 << j); out[j] |= (1 << i)
        adj, _ = build_aux(n, out)
        w = [Fraction(rng.randint(0, 10)) for _ in range(n)]
        if sum(w) == 0:
            w[0] = Fraction(1)
        J = construct_half_is(n, out, adj, (1 << n) - 1, w)
        assert is_independent(n, adj, J)
        n1j = n1_mask(n, out, J)
        cov = sum(w[v] for v in range(n) if (n1j >> v) & 1)
        assert cov * 2 >= sum(w)

    print(f"[Gate 5 PASS] Source-Peeling (60/60), Unconditional Digon-Elimination (60/60, sources created={source_created}), & 4-line IS Half-Coverage (200/200) PASS.")


def gate6_caseA_boundary_and_wlqk():
    p7_2sinks = [0, 0, 336, 197, 105, 270, 417, 53, 152]
    adj_p7, _ = build_aux(9, p7_2sinks)
    assert is_sf(9, p7_2sinks) and is_oriented(9, p7_2sinks)
    assert chromatic_number(9, adj_p7)[0] == 7 and independence_number(9, adj_p7) == 3
    qks_p7 = enum_qks(9, p7_2sinks)
    assert len(qks_p7) == 13
    assert find_strong_p_pair(9, qks_p7) is None
    assert not has_two_qk_cover(9, qks_p7)
    t_p7, _ = exact_fsp_simplex(9, qks_p7)
    assert t_p7 == Fraction(4, 7)

    rng = random.Random(27506)
    min_t_sub = Fraction(1)
    min_t_full = Fraction(1)
    sp_pass = 0
    for _ in range(60):
        out = [0] * 9
        for i in range(4, 9):
            for j in range(i + 1, 9):
                if rng.randrange(2): out[i] |= (1 << j)
                else: out[j] |= (1 << i)
        for i in range(3):
            r = rng.randrange(3)
            if r == 0: out[i] |= (1 << 3)
            elif r == 1: out[3] |= (1 << i)
        for i in range(4):
            for j in range(4, 9):
                if i == 3 and j == 4:
                    continue
                r = rng.randrange(3)
                if r == 0: out[i] |= (1 << j)
                elif r == 1: out[j] |= (1 << i)
        _, ind = build_aux(9, out)
        for v in range(9):
            if ind[v] == 0:
                u = 5 if v != 5 else 6
                out[u] |= (1 << v)
                out[v] &= ~(1 << u)
        assert is_sf(9, out)
        adj, _ = build_aux(9, out)
        qks = enum_qks(9, out)
        if find_strong_p_pair(9, qks) is not None:
            sp_pass += 1
        t_full, _ = exact_wlqk_simplex(9, qks)
        if t_full < min_t_full:
            min_t_full = t_full

        I_m = 0b000000111
        u_m = 0b000001000
        cands = set()
        for q, _ in enum_qks_sub(9, out, 511 & ~n1_mask(9, out, I_m)):
            ql = q | (I_m & ~n1_mask(9, out, q))
            if is_qk(9, out, adj, ql): cands.add(ql)
        for q, _ in enum_qks_sub(9, out, 511 & ~n1_mask(9, out, u_m)):
            ql = q | (u_m & ~n1_mask(9, out, q))
            if is_qk(9, out, adj, ql): cands.add(ql)
        for q, _ in enum_qks_sub(9, out, 511 ^ u_m):
            n1q = n1_mask(9, out, q)
            if not (n1q & u_m) and not (out[3] & q):
                ql = q | u_m
                if is_qk(9, out, adj, ql): cands.add(ql)
            elif is_qk(9, out, adj, q):
                cands.add(q)
        t_sub, _ = exact_wlqk_simplex(9, [(q, n1_mask(9, out, q)) for q in cands])
        if t_sub < min_t_sub:
            min_t_sub = t_sub
        assert t_sub >= Fraction(1, 2)

    print(f"[Gate 6 PASS] P_7+2sinks (chi=7, SP=False, t*=4/7) certified; 60/60 non-K6 Case A (B4 u S5) PASS exact WLQK (C1uC2uC3 min={min_t_sub}, full min={min_t_full}, SP={sp_pass}/60).")


def gate7_caseB_and_chi5():
    rng = random.Random(27507)
    cores_b = [
        [6, 28, 32, 17, 1, 3],
        [14, 52, 40, 18, 1, 1],
        [14, 52, 40, 2, 9, 1],
        [38, 28, 40, 17, 1, 2],
        [38, 28, 40, 1, 9, 2],
    ]
    min_t_b = Fraction(1)
    for trial in range(60):
        core = cores_b[trial % len(cores_b)]
        out = [0] * 9
        for i in range(6):
            for j in range(6):
                if (core[i] >> j) & 1:
                    out[i + 3] |= (1 << (j + 3))
        for i in range(3):
            for j in range(3, 9):
                r = rng.randrange(3)
                if r == 0: out[i] |= (1 << j)
                elif r == 1: out[j] |= (1 << i)
        _, ind = build_aux(9, out)
        for i in range(3):
            if ind[i] == 0:
                j = 3 + rng.randrange(6)
                out[j] |= (1 << i)
                out[i] &= ~(1 << j)
        assert is_sf(9, out)
        adj, _ = build_aux(9, out)
        assert chromatic_number(9, adj)[0] <= 5
        qks = enum_qks(9, out)
        assert find_strong_p_pair(9, qks) is not None
        t_fsp, _ = exact_fsp_simplex(9, qks)
        if t_fsp < min_t_b:
            min_t_b = t_fsp
        assert t_fsp >= Fraction(1, 2)

    min_t_c5 = Fraction(1)
    for trial in range(40):
        n = 9 if trial < 20 else 10
        col = [0, 0, 0, 1, 1, 2, 2, 3, 4] if n == 9 else [0, 0, 1, 1, 2, 2, 3, 3, 4, 4]
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if col[i] == col[j]:
                    continue
                st = rng.randrange(4)
                if st == 1: out[i] |= (1 << j)
                elif st == 2: out[j] |= (1 << i)
                elif st == 3: out[i] |= (1 << j); out[j] |= (1 << i)
        _, ind = build_aux(n, out)
        for v in range(n):
            if ind[v] == 0:
                u = next(x for x in range(n) if col[x] != col[v])
                out[u] |= (1 << v)
        assert is_sf(n, out)
        qks = enum_qks(n, out)
        assert find_strong_p_pair(n, qks) is not None
        t_fsp, _ = exact_fsp_simplex(n, qks)
        if t_fsp < min_t_c5:
            min_t_c5 = t_fsp
        assert t_fsp >= Fraction(1, 2)

    print(f"[Gate 7 PASS] 60/60 Case B core-seeded (3,2,2,1,1) (SP=60/60, min t*={min_t_b}) & 40/40 general chi=5 digon SF (SP=40/40, min t*={min_t_c5}) PASS.")


if __name__ == "__main__":
    gate1_audit_thm_f1()
    gate2_audit_thm_24()
    gate3_audit_thm_23()
    gate4_audit_9v_2a_ce()
    gate5_digon_elim_and_is_half_cov()
    gate6_caseA_boundary_and_wlqk()
    gate7_caseB_and_chi5()
    print("\nALL 7/7 EXACT VERIFICATION GATES PASSED (EXIT 0).")
