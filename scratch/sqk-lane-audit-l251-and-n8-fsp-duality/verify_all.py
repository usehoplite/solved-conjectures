#!/usr/bin/env python3
"""
SQK Lane 254 — Exact Integer / fractions.Fraction Verifier
Covers:
  Gate 1: Audit of Lane 251 Theorem 2.1 (4^6 4v OKP, N7* uniqueness/Strong-P/t_opt=5/8, 160 n<=7 SF FSP)
  Gate 2: Audit of Lane 251 Theorems 2.2, 2.3, 2.4 ({v}+Two-KP lift, Case-A 4-QK dual, n=8 reduction)
  Gate 3: Audit of Lane 251 Theorems 3.A, 3.A', 3.B (digon d^+=1 lift, ori 3-cycle lift + p_A<=1/2 note,
          3 sharp 5v C4 obstructions, SQK(D^{+w}) duality, W4_sep)
  Gate 4: Target 2 — NEW Theorem 2.A (Exact separation: All-integer-w SQK(D^{+w}) =/=> FSP(D) via D7_gap & D11_gap)
  Gate 5: Target 3 — NEW Theorem 3.1 (Universal Quantitative FSP for D = {v} u S, S semicomplete, n>=4; 300 dual + 51 P7+v orbits)
  Gate 6: Target 3 — NEW Theorem 3.2 (All 16,256 SF N7*+v extensions Strong-P + 150 adversarial n=8 SF FSP)
"""
from fractions import Fraction
from itertools import permutations, product
import random


# ============================================================
# Core Digraph & Exact Rational Simplex Primitives
# ============================================================

def is_sf(n, adj):
    indeg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                indeg[v] += 1
    return all(d >= 1 for d in indeg)


def is_semicomplete(n, adj):
    for u in range(n):
        for v in range(u + 1, n):
            if not (((adj[u] >> v) & 1) or ((adj[v] >> u) & 1)):
                return False
    return True


def is_qk(n, adj, mask):
    if mask == 0:
        return False
    full = (1 << n) - 1
    n1 = mask
    for u in range(n):
        if (mask >> u) & 1:
            if adj[u] & mask:
                return False
            n1 |= adj[u]
    n2 = n1
    for u in range(n):
        if (n1 >> u) & 1:
            n2 |= adj[u]
    return n2 == full


def all_qks(n, adj):
    full = (1 << n) - 1
    qks = []
    for mask in range(1, 1 << n):
        ok = True
        n1 = mask
        for u in range(n):
            if (mask >> u) & 1:
                if adj[u] & mask:
                    ok = False
                    break
                n1 |= adj[u]
        if not ok:
            continue
        n2 = n1
        for u in range(n):
            if (n1 >> u) & 1:
                n2 |= adj[u]
        if n2 == full:
            qks.append((mask, mask.bit_count(), n1))
    return qks


def has_out_kernel(n, adj):
    full = (1 << n) - 1
    for mask in range(1, 1 << n):
        ok = True
        cov = mask
        for u in range(n):
            if (mask >> u) & 1:
                if adj[u] & mask:
                    ok = False
                    break
                cov |= adj[u]
        if ok and cov == full:
            return True
    return False


def induced_sub(n, adj, subset_mask):
    verts = [i for i in range(n) if (subset_mask >> i) & 1]
    k = len(verts)
    sub = [0] * k
    for i in range(k):
        m = 0
        for j in range(k):
            if (adj[verts[i]] >> verts[j]) & 1:
                m |= (1 << j)
        sub[i] = m
    return k, sub, verts


def is_okp(n, adj):
    for sub_mask in range(1, 1 << n):
        k, sub, _ = induced_sub(n, adj, sub_mask)
        if not has_out_kernel(k, sub):
            return False
    return True


def has_induced_c3(n, adj):
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                ab = (adj[a] >> b) & 1
                ba = (adj[b] >> a) & 1
                bc = (adj[b] >> c) & 1
                cb = (adj[c] >> b) & 1
                ca = (adj[c] >> a) & 1
                ac = (adj[a] >> c) & 1
                if (ab and not ba and bc and not cb and ca and not ac) or (
                    ba and not ab and cb and not bc and ac and not ca
                ):
                    return True
    return False


def is_two_kp(n, adj):
    full = (1 << n) - 1
    for A in range(1, full + 1, 2):
        B = full ^ A
        kA, subA, _ = induced_sub(n, adj, A)
        if kA <= 2:
            okA = True
        elif kA == 3:
            okA = not has_induced_c3(3, subA)
        else:
            okA = is_okp(kA, subA)
        if not okA:
            continue
        if B == 0:
            return True
        kB, subB, _ = induced_sub(n, adj, B)
        if kB <= 2:
            okB = True
        elif kB == 3:
            okB = not has_induced_c3(3, subB)
        else:
            okB = is_okp(kB, subB)
        if okB:
            return True
    return False


def find_strong_p_pair(n, qks):
    full = (1 << n) - 1
    for i in range(len(qks)):
        if qks[i][1] * 2 <= n and qks[i][2] == full:
            return (qks[i], qks[i])
        for j in range(i + 1, len(qks)):
            if qks[i][1] + qks[j][1] <= n and (qks[i][2] | qks[j][2]) == full:
                return (qks[i], qks[j])
    return None


def solve_fsp_exact(n, qks, t_target=Fraction(1, 2), enforce_size=True):
    """
    Exact Phase-I simplex in fractions.Fraction.
    Checks feasibility of:
      sum p_i = 1, p_i >= 0,
      sum |Q_i| p_i <= n/2   (if enforce_size),
      sum 1_{v in N^+[Q_i]} p_i >= t_target  for all v in V.
    Returns (feasible: bool, distribution_dict_or_None).
    """
    m_q = len(qks)
    if m_q == 0:
        return False, None
    if t_target <= Fraction(1, 2):
        sp = find_strong_p_pair(n, qks)
        if sp is not None:
            q1, q2 = sp
            if q1[0] == q2[0]:
                return True, {q1[0]: Fraction(1)}
            return True, {q1[0]: Fraction(1, 2), q2[0]: Fraction(1, 2)}

    nrows = (n + 2) if enforce_size else (n + 1)
    sz_offset = 1 if enforce_size else 0
    nv = m_q + sz_offset + n
    na = 1 + n
    total_cols = nv + na
    tab = [[Fraction(0) for _ in range(total_cols + 1)] for _ in range(nrows + 1)]

    for i in range(m_q):
        tab[0][i] = Fraction(1)
    tab[0][nv] = Fraction(1)
    tab[0][-1] = Fraction(1)

    cov_row_start = 1
    basis = [nv]
    if enforce_size:
        for i in range(m_q):
            tab[1][i] = Fraction(qks[i][1])
        tab[1][m_q] = Fraction(1)
        tab[1][-1] = Fraction(n, 2)
        basis.append(m_q)
        cov_row_start = 2

    for v in range(n):
        r = cov_row_start + v
        for i in range(m_q):
            if (qks[i][2] >> v) & 1:
                tab[r][i] = Fraction(1)
        tab[r][m_q + sz_offset + v] = Fraction(-1)
        tab[r][nv + 1 + v] = Fraction(1)
        tab[r][-1] = t_target
        basis.append(nv + 1 + v)

    for c in range(nv, total_cols):
        tab[nrows][c] = Fraction(1)
    art_rows = [0] + list(range(cov_row_start, nrows))
    for r in art_rows:
        for c in range(total_cols + 1):
            tab[nrows][c] -= tab[r][c]

    while True:
        enter = -1
        for c in range(total_cols):
            if tab[nrows][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(nrows):
            if tab[r][enter] > 0:
                ratio = tab[r][-1] / tab[r][enter]
                if (
                    best_ratio is None
                    or ratio < best_ratio
                    or (ratio == best_ratio and basis[r] < basis[leave])
                ):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            break
        piv = tab[leave][enter]
        for c in range(total_cols + 1):
            tab[leave][c] /= piv
        for r in range(nrows + 1):
            if r != leave and tab[r][enter] != 0:
                fac = tab[r][enter]
                for c in range(total_cols + 1):
                    tab[r][c] -= fac * tab[leave][c]
        basis[leave] = enter

    if -tab[nrows][-1] != 0:
        return False, None

    dist = {}
    for r in range(nrows):
        if basis[r] < m_q and tab[r][-1] > 0:
            dist[qks[basis[r]][0]] = tab[r][-1]
    assert sum(dist.values()) == Fraction(1)
    if enforce_size:
        esz = sum(p * m.bit_count() for m, p in dist.items())
        assert esz <= Fraction(n, 2)
    qmap = {m: n1 for m, _, n1 in qks}
    for v in range(n):
        cov_v = sum(p for m, p in dist.items() if (qmap[m] >> v) & 1)
        assert cov_v >= t_target
    return True, dist


def random_sf_digraph(rng, n, p_arc=0.4, oriented=False):
    while True:
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if oriented:
                    if rng.random() < p_arc:
                        if rng.random() < 0.5:
                            adj[u] |= (1 << v)
                        else:
                            adj[v] |= (1 << u)
                else:
                    if rng.random() < p_arc:
                        adj[u] |= (1 << v)
                    if rng.random() < p_arc:
                        adj[v] |= (1 << u)
        if is_sf(n, adj):
            return adj


# ============================================================
# Gate 1: Audit of Lane 251 Theorem 2.1 (n <= 7 Universal FSP)
# ============================================================

def gate_1():
    print("[Gate 1] Auditing Lane 251 Theorem 2.1 (4^6 4v OKP, N7*, 160 n<=7 SF FSP)...")
    pairs4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    non_okp = 0
    non_okp_no_c3 = 0
    semi_count = 0
    for code in range(1 << 12):
        adj = [0, 0, 0, 0]
        for e, (u, v) in enumerate(pairs4):
            st = (code >> (2 * e)) & 3
            if st & 1:
                adj[u] |= (1 << v)
            if st & 2:
                adj[v] |= (1 << u)
        if not is_okp(4, adj):
            non_okp += 1
            if not has_induced_c3(4, adj):
                non_okp_no_c3 += 1
                if is_semicomplete(4, adj):
                    semi_count += 1
    assert non_okp == 470
    assert non_okp_no_c3 == 6 and semi_count == 6

    N7_l251 = [14, 52, 88, 82, 97, 13, 3]
    N7_canon = [6, 28, 104, 49, 37, 67, 26]
    assert is_sf(7, N7_l251)
    assert not is_semicomplete(7, N7_l251)
    assert not is_two_kp(7, N7_l251)
    iso_ok = any(
        all(
            sum(((N7_l251[perm[i]] >> perm[j]) & 1) << j for j in range(7)) == N7_canon[i]
            for i in range(7)
        )
        for perm in permutations(range(7))
    )
    assert iso_ok
    assert is_qk(7, N7_l251, 1 << 0) and is_qk(7, N7_l251, 1 << 4)
    assert ((1 << 0) | N7_l251[0] | (1 << 4) | N7_l251[4]) == 0b1111111
    qks_n7 = all_qks(7, N7_l251)
    ok_58, _ = solve_fsp_exact(7, qks_n7, Fraction(5, 8))
    ok_above, _ = solve_fsp_exact(7, qks_n7, Fraction(5001, 8000))
    assert ok_58 and not ok_above

    rng = random.Random(25401)
    special = [
        (2, [1 << 1, 1 << 0]),
        (7, N7_l251),
        (7, [6, 12, 112, 5, 43, 75, 27]),
        (7, [6, 28, 104, 49, 37, 67, 27]),
        (7, [14, 28, 104, 112, 37, 67, 19]),
        (7, [14, 52, 88, 98, 41, 69, 19]),
        (7, [1 << 1, 1 << 2, 1 << 0, 1 << 4, 1 << 5, 1 << 6, 1 << 3]),
        (7, [2 | 4 | 8 | 16 | 32 | 64, 1, 0, 0, 0, 0, 0]),
    ]
    checked = 0
    for n, adj in special:
        assert is_sf(n, adj)
        ok, _ = solve_fsp_exact(n, all_qks(n, adj))
        assert ok
        checked += 1
    while checked < 160:
        n = rng.choice([3, 4, 5, 6, 7])
        p = rng.choice([0.25, 0.4, 0.6, 0.8])
        ori = (checked % 3 == 0)
        adj = random_sf_digraph(rng, n, p_arc=p, oriented=ori)
        ok, _ = solve_fsp_exact(n, all_qks(n, adj))
        assert ok
        checked += 1
    print(f"  PASS: 4v OKP (470 non-OKP, 6 K4*), N7* Strong-P & t_opt=5/8, {checked}/160 n<=7 SF FSP.")


# ============================================================
# Gate 2: Audit of Lane 251 Theorems 2.2, 2.3, 2.4
# ============================================================

def gate_2():
    print("[Gate 2] Auditing Lane 251 Theorems 2.2, 2.3, 2.4 ({v}+Two-KP lift, Case-A 4-QK dual, n=8)...")
    rng = random.Random(25402)
    thm22_checked = 0
    thm22_closed = 0
    thm23_checked = 0

    for _ in range(5000):
        if thm22_checked >= 120 and thm23_checked >= 100:
            break
        n = rng.choice([6, 7])
        adj = random_sf_digraph(rng, n, p_arc=rng.choice([0.35, 0.5, 0.65]), oriented=(rng.random() < 0.5))
        v = n - 1
        H_mask = (1 << (n - 1)) - 1
        kH, subH, _ = induced_sub(n, adj, H_mask)
        if not is_sf(kH, subH) or not is_two_kp(kH, subH):
            continue
        out_v = adj[v]
        d_plus = out_v.bit_count()
        if d_plus == 0:
            continue
        R_mask = H_mask & (~out_v)
        if R_mask == 0:
            continue
        kR, subR, vertsR = induced_sub(n, adj, R_mask)
        if not is_sf(kR, subR):
            continue
        qksR = all_qks(kR, subR)
        spR = find_strong_p_pair(kR, qksR)
        assert spR is not None
        in_v = sum((1 << u) for u in range(n - 1) if (adj[u] >> v) & 1)

        def map_back(maskR):
            m = 0
            for idx, orig in enumerate(vertsR):
                if (maskR >> idx) & 1:
                    m |= (1 << orig)
            return m

        S1 = map_back(spR[0][0])
        S2 = map_back(spR[1][0])
        S1t = S1 if (S1 & in_v) else (S1 | (1 << v))
        S2t = S2 if (S2 & in_v) else (S2 | (1 << v))
        assert is_qk(n, adj, S1t) and is_qk(n, adj, S2t)

        def n1_of(m):
            c = m
            for u in range(n):
                if (m >> u) & 1:
                    c |= adj[u]
            return c

        assert ((n1_of(S1t) >> v) & 1) and ((n1_of(S2t) >> v) & 1)

        if thm22_checked < 120:
            thm22_checked += 1
            if (not (S1 & in_v)) or (not (S2 & in_v)):
                assert S1t.bit_count() + S2t.bit_count() <= n
                assert (n1_of(S1t) | n1_of(S2t)) == ((1 << n) - 1)
                thm22_closed += 1

        if thm23_checked < 100 and (S1 & in_v) and (S2 & in_v):
            qksH = all_qks(kH, subH)
            spH = find_strong_p_pair(kH, qksH)
            assert spH is not None
            Q1, Q2 = spH[0][0], spH[1][0]
            if is_qk(n, adj, Q1) and is_qk(n, adj, Q2):
                w = [Fraction(rng.randint(0, 9), rng.randint(1, 3)) for _ in range(n)]
                lam = Fraction(rng.randint(1, 5), rng.randint(1, 3))
                phi_star = (sum(w) - lam * n) / 2

                def phi(m):
                    c = n1_of(m)
                    return sum(w[u] for u in range(n) if (c >> u) & 1) - lam * m.bit_count()

                lhs = phi(Q1) + phi(Q2) + phi(S1) + phi(S2)
                w_out_v = sum(w[u] for u in range(n) if (out_v >> u) & 1)
                rhs = 4 * phi_star + lam * (d_plus + 2) - w_out_v
                assert lhs >= rhs
                thm23_checked += 1

    assert thm22_checked == 120 and thm23_checked == 100
    print(f"  PASS: Thm 2.2 ({thm22_checked}/120 lifts valid, {thm22_closed} direct Strong-P), Thm 2.3 ({thm23_checked}/100 Case-A 4-QK dual).")


# ============================================================
# Gate 3: Audit of Lane 251 Theorems 3.A, 3.A', 3.B
# ============================================================

def gate_3():
    print("[Gate 3] Auditing Lane 251 Theorems 3.A, 3.A', 3.B & 5v C4 obstructions...")
    rng = random.Random(25403)

    # 3a. Theorem 3.A (Digon d^+(v)=1 FSP Lift) on 120 exact Fraction instances
    b1_cnt, b2_cnt = 0, 0
    for trial in range(120):
        n = rng.choice([4, 5, 6, 7])
        adj_p = random_sf_digraph(rng, n - 1, p_arc=0.45, oriented=(trial % 2 == 0))
        qks_p = all_qks(n - 1, adj_p)
        ok, mu_p = solve_fsp_exact(n - 1, qks_p)
        assert ok
        adj = adj_p[:] + [1 << 0]
        adj[0] |= (1 << (n - 1))
        for x in range(1, n - 1):
            if rng.random() < 0.35:
                adj[x] |= (1 << (n - 1))
        v = n - 1
        u = 0
        in_v = sum((1 << x) for x in range(n - 1) if (adj[x] >> v) & 1)

        pA = pB1 = pB2 = pC1 = pC2 = Fraction(0)
        cls = {}
        for m, prob in mu_p.items():
            n1_p = m
            for x in range(n - 1):
                if (m >> x) & 1:
                    n1_p |= adj_p[x]
            if (m >> u) & 1:
                cls[m] = 'A'
                pA += prob
            elif (n1_p >> u) & 1:
                if m & in_v:
                    cls[m] = 'B1'
                    pB1 += prob
                else:
                    cls[m] = 'B2'
                    pB2 += prob
            else:
                if m & in_v:
                    cls[m] = 'C1'
                    pC1 += prob
                else:
                    cls[m] = 'C2'
                    pC2 += prob

        assert pC1 + pC2 <= Fraction(1, 2)
        mu = {}

        def add_mass(mask, val):
            if val > 0:
                mu[mask] = mu.get(mask, Fraction(0)) + val

        if pB2 <= Fraction(1, 2):
            b1_cnt += 1
            for m, prob in mu_p.items():
                add_mass((m | (1 << v)) if cls[m] == 'C2' else m, prob)
        else:
            b2_cnt += 1
            theta = (Fraction(1, 2) - (pA + pB1 + pC1 + pC2)) / pB2
            assert Fraction(0) < theta < Fraction(1)
            for m, prob in mu_p.items():
                if cls[m] == 'C2':
                    add_mass(m | (1 << v), prob)
                elif cls[m] == 'B2':
                    add_mass(m | (1 << v), prob * theta)
                    add_mass(m, prob * (1 - theta))
                else:
                    add_mass(m, prob)

        assert sum(mu.values()) == Fraction(1)
        esz = Fraction(0)
        cov = [Fraction(0)] * n
        for m, prob in mu.items():
            assert is_qk(n, adj, m)
            esz += prob * m.bit_count()
            n1 = m
            for x in range(n):
                if (m >> x) & 1:
                    n1 |= adj[x]
            for x in range(n):
                if (n1 >> x) & 1:
                    cov[x] += prob
        assert esz <= Fraction(n, 2)
        assert all(c >= Fraction(1, 2) for c in cov)

    # 3b. Theorem 3.A' (Conditional Oriented d^+(v)=1 3-Cycle FSP Lift) + p_A <= 1/2 sharpness witness
    thm3ap_cnt = 0
    for _ in range(1000):
        if thm3ap_cnt >= 100:
            break
        n = rng.choice([5, 6, 7])
        adj_p = random_sf_digraph(rng, n - 1, p_arc=0.4, oriented=True)
        u = 0
        if adj_p[u] == 0:
            continue
        qks_p = all_qks(n - 1, adj_p)
        ok, mu_p = solve_fsp_exact(n - 1, qks_p)
        assert ok
        w_cands = [x for x in range(n - 1) if (adj_p[u] >> x) & 1]
        w_pick = rng.choice(w_cands)
        adj = adj_p[:] + [1 << u]
        adj[w_pick] |= (1 << (n - 1))
        for x in range(1, n - 1):
            if x != w_pick and rng.random() < 0.25:
                adj[x] |= (1 << (n - 1))
        v = n - 1
        in_v = sum((1 << x) for x in range(n - 1) if (adj[x] >> v) & 1)
        pA = sum(prob for m, prob in mu_p.items() if (m >> u) & 1)
        pB1 = sum(prob for m, prob in mu_p.items() if not ((m >> u) & 1) and not (m & in_v))
        if pA <= Fraction(1, 2) and pB1 <= Fraction(1, 2):
            mu = {}
            for m, prob in mu_p.items():
                nm = (m | (1 << v)) if (not ((m >> u) & 1) and not (m & in_v)) else m
                mu[nm] = mu.get(nm, Fraction(0)) + prob
            esz = sum(prob * m.bit_count() for m, prob in mu.items())
            assert esz <= Fraction(n, 2)
            for m in mu:
                assert is_qk(n, adj, m)
            cov_v = Fraction(0)
            for m, prob in mu.items():
                n1 = m
                for x in range(n):
                    if (m >> x) & 1:
                        n1 |= adj[x]
                if (n1 >> v) & 1:
                    cov_v += prob
            assert cov_v >= Fraction(1, 2)
            thm3ap_cnt += 1
    assert thm3ap_cnt == 100

    # Sharpness witness for p_A <= 1/2 in Thm 3.A': D'=K3^<->, mu'=delta_{0} has p_B1=0<=1/2 but p_A=1>1/2
    adj_pa = [0b0110, 0b1101, 0b0011, 0b0001]
    assert is_sf(4, adj_pa) and is_qk(4, adj_pa, 1 << 0)
    assert ((1 << 0) | adj_pa[0]) & (1 << 3) == 0

    # 3c. 3 sharp 5-vertex black-box obstructions (ori d^+=1 no-C3, ori d^-=1, digon d^-=1; all satisfy FSP)
    # (i) Oriented d^+(4)=1 (4->0, 3->4, no 3-cycle): D'=C4+(0->2) has FSP mu'=0.5*{0}+0.5*{3},
    #     but {0} is not a QK of D and {0,4} is not independent.
    d5_ori_out = [(1 << 1) | (1 << 2), 1 << 2, 1 << 3, (1 << 0) | (1 << 4), 1 << 0]
    assert is_sf(5, d5_ori_out) and d5_ori_out[4].bit_count() == 1
    assert not ((d5_ori_out[0] >> 4) & 1)  # oriented d^+(4)=1
    _, sub_oo, _ = induced_sub(5, d5_ori_out, 0b01111)
    assert is_sf(4, sub_oo) and is_qk(4, sub_oo, 1 << 0) and is_qk(4, sub_oo, 1 << 3)
    assert (((1 << 0) | sub_oo[0]) | ((1 << 3) | sub_oo[3])) == 0b1111  # mu'=0.5*{0}+0.5*{3} is FSP on D'
    assert not is_qk(5, d5_ori_out, 1 << 0) and not is_qk(5, d5_ori_out, (1 << 0) | (1 << 4))

    # (ii) Oriented d^-(4)=1 (0->4, 4->{1,2}): D' has FSP mu'=0.5*{1}+0.5*{2},
    #      neither 1-covers 4 and neither can accept 4 (4->1, 4->2).
    d5_ori_in = [
        (1 << 2) | (1 << 4),
        (1 << 0) | (1 << 3),
        (1 << 1) | (1 << 3),
        (1 << 0) | (1 << 1),
        (1 << 1) | (1 << 2),
    ]
    assert is_sf(5, d5_ori_in)
    assert sum((d5_ori_in[x] >> 4) & 1 for x in range(4)) == 1 and not ((d5_ori_in[4] >> 0) & 1)
    _, sub_oi, _ = induced_sub(5, d5_ori_in, 0b01111)
    assert is_sf(4, sub_oi) and is_qk(4, sub_oi, 1 << 1) and is_qk(4, sub_oi, 1 << 2)
    assert (((1 << 1) | sub_oi[1]) | ((1 << 2) | sub_oi[2])) == 0b1111  # mu'=0.5*{1}+0.5*{2} is FSP on D'
    assert not ((d5_ori_in[1] >> 4) & 1) and not ((d5_ori_in[2] >> 4) & 1)
    assert ((d5_ori_in[4] >> 1) & 1) and ((d5_ori_in[4] >> 2) & 1)

    # (iii) Digon d^-(4)=1 (0<->4, 4->{0,1,2}): same D' and mu'=0.5*{1}+0.5*{2}, same obstruction.
    d5_dig_in = [
        (1 << 2) | (1 << 4),
        (1 << 0) | (1 << 3),
        (1 << 1) | (1 << 3),
        (1 << 0) | (1 << 1),
        (1 << 0) | (1 << 1) | (1 << 2),
    ]
    assert is_sf(5, d5_dig_in)
    assert sum((d5_dig_in[x] >> 4) & 1 for x in range(4)) == 1 and ((d5_dig_in[4] >> 0) & 1)
    _, sub_di, _ = induced_sub(5, d5_dig_in, 0b01111)
    assert is_sf(4, sub_di) and is_qk(4, sub_di, 1 << 1) and is_qk(4, sub_di, 1 << 2)
    assert (((1 << 1) | sub_di[1]) | ((1 << 2) | sub_di[2])) == 0b1111
    assert not ((d5_dig_in[1] >> 4) & 1) and not ((d5_dig_in[2] >> 4) & 1)
    assert ((d5_dig_in[4] >> 1) & 1) and ((d5_dig_in[4] >> 2) & 1)
    for g in [d5_ori_out, d5_ori_in, d5_dig_in]:
        ok, _ = solve_fsp_exact(5, all_qks(5, g))
        assert ok

    # 3d. Theorem 3.B: SQK(D^{+w}) <=> FSP dual at lam=1 on integer w (100 exact checks)
    for _ in range(100):
        n = rng.choice([3, 4, 5])
        adj = random_sf_digraph(rng, n, p_arc=0.45)
        w = [rng.randint(0, 3) for _ in range(n)]
        N = n + sum(w)
        adj_w = [adj[u] for u in range(n)] + [0] * sum(w)
        cur = n
        for u in range(n):
            for _ in range(w[u]):
                adj_w[u] |= (1 << cur)
                cur += 1
        assert is_sf(N, adj_w)
        qks_d = all_qks(n, adj)
        dual_holds = any(
            sum(w[v] for v in range(n) if (n1 >> v) & 1) - sz >= Fraction(sum(w) - n, 2)
            for _, sz, n1 in qks_d
        )
        if N <= 11:
            qks_w = all_qks(N, adj_w)
            sqk_w = any(2 * sz <= N for _, sz, _ in qks_w)
            assert sqk_w == dual_holds
        else:
            min_comp = min(sz + sum(w[v] for v in range(n) if not ((n1 >> v) & 1)) for _, sz, n1 in qks_d)
            assert (2 * min_comp <= N) == dual_holds

    # 3e. 4v non-SF separation W4_sep
    w4_sep = [1 << 2, 1 << 2, 1 << 3, 0]
    qks_w4 = all_qks(4, w4_sep)
    assert any(2 * sz <= 4 for _, sz, _ in qks_w4)
    ok_wlqk, _ = solve_fsp_exact(4, qks_w4, Fraction(1, 2), enforce_size=False)
    ok_fsp, _ = solve_fsp_exact(4, qks_w4, Fraction(1, 1000), enforce_size=True)
    assert ok_wlqk and not ok_fsp
    w_unit = [0, 0, 0, 1]
    assert not any(
        sum(w_unit[v] for v in range(4) if (n1 >> v) & 1) - sz >= Fraction(sum(w_unit) - 4, 2)
        for _, sz, n1 in qks_w4
    )
    print(f"  PASS: Thm 3.A (120/120, branches=[{b1_cnt},{b2_cnt}]), Thm 3.A' (100/100 + p_A witness), 3 C4 obstructions, Thm 3.B (100/100 + W4_sep).")


# ============================================================
# Gate 4: Target 2 — NEW Theorem 2.A (Exact Separation D7_gap & D11_gap)
# ============================================================

def build_d_gap(m):
    s = 2 * m + 1
    x = s
    n = 2 * s + 1
    adj = [0] * n
    for i in range(s):
        adj[i] |= (1 << x)
    for j in range(s):
        adj[x] |= (1 << (s + 1 + j))
    for j in range(s):
        for d in range(1, m + 1):
            adj[s + 1 + j] |= (1 << (s + 1 + ((j + d) % s)))
    return n, adj


def gate_4():
    print("[Gate 4] Verifying Target 2 NEW Theorem 2.A (Exact Separation: All-Int-w SQK(D^{+w}) =/=> FSP(D))...")
    for m in [1, 2]:
        n, adj = build_d_gap(m)
        s = 2 * m + 1
        qks = all_qks(n, adj)
        assert len(qks) == s + 1
        assert any(2 * sz <= n for _, sz, _ in qks)
        t_wlqk = Fraction(m + 1, 2 * m + 1)
        ok_wlqk, _ = solve_fsp_exact(n, qks, t_wlqk, enforce_size=False)
        assert ok_wlqk
        t_opt = Fraction(m + 1, 4 * m + 2)
        ok_t, _ = solve_fsp_exact(n, qks, t_opt, enforce_size=True)
        ok_above, _ = solve_fsp_exact(n, qks, t_opt + Fraction(1, 10000), enforce_size=True)
        assert ok_t and not ok_above
        w_cert = [0] * (s + 1) + [2] * s
        lam_cert = 3
        rhs = Fraction(sum(w_cert) - lam_cert * n, 2)
        for _, sz, n1 in qks:
            lhs = sum(w_cert[v] for v in range(n) if (n1 >> v) & 1) - lam_cert * sz
            assert lhs < rhs
        if m == 1:
            for wi in product(range(3), repeat=7):
                rhs1 = Fraction(sum(wi) - 7, 2)
                assert any(
                    sum(wi[v] for v in range(7) if (n1 >> v) & 1) - sz >= rhs1
                    for _, sz, n1 in qks
                )
    print("  PASS: D7_gap (t_opt=1/3, t_WLQK=2/3) & D11_gap (t_opt=3/10, t_WLQK=3/5) + all {0,1,2}^7 int weights PASS.")


# ============================================================
# Gate 5: Target 3 — NEW Theorem 3.1 (D = {v} u Semicomplete, n >= 4)
# ============================================================

def verify_v_plus_semi_dual(n, adj, w):
    v = n - 1
    in_v = set(u for u in range(n - 1) if (adj[u] >> v) & 1)
    out_v = set(u for u in range(n - 1) if (adj[v] >> u) & 1)
    S0 = set(range(n - 1)) - in_v - out_v
    B = set()
    for x in out_v - in_v:
        n1_s = (adj[x] & ((1 << (n - 1)) - 1)) | (1 << x)
        if not any((n1_s >> u) & 1 for u in in_v):
            B.add(x)
    Vp = set(range(n)) - B
    best_key = None
    best_mask = None
    for x in Vp:
        if x == v:
            cmask = 1 << v
        elif x in S0:
            cmask = (1 << x) | (1 << v)
        else:
            cmask = 1 << x
        A = cmask
        for u in range(n):
            if (cmask >> u) & 1:
                A |= adj[u]
        wA = sum(w[u] for u in range(n) if (A >> u) & 1)
        key = (wA, A.bit_count())
        if best_key is None or key > best_key:
            best_key = key
            best_mask = cmask
    assert is_qk(n, adj, best_mask)
    assert best_mask.bit_count() <= 2
    assert best_key[0] * (2 * n) >= sum(w) * (n + 1)


def gate_5():
    print("[Gate 5] Verifying Target 3 NEW Theorem 3.1 (300 exact duals + all 51 P7+v non-SP orbits)...")
    rng = random.Random(25405)
    for trial in range(300):
        n = rng.choice([4, 5, 6, 7, 8, 9, 10])
        adj = [0] * n
        p_digon = rng.choice([0.0, 0.15, 0.4, 0.75])
        for i in range(n - 1):
            for j in range(i + 1, n - 1):
                if rng.random() < p_digon:
                    adj[i] |= (1 << j)
                    adj[j] |= (1 << i)
                elif rng.random() < 0.5:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        for i in range(n - 1):
            st = rng.randint(0, 3)
            if st & 1:
                adj[n - 1] |= (1 << i)
            if st & 2:
                adj[i] |= (1 << (n - 1))
        if trial % 3 == 0:
            w = [Fraction(rng.randint(0, 10), rng.randint(1, 3)) for _ in range(n)]
        elif trial % 3 == 1:
            w = [Fraction(rng.randint(0, 2)) for _ in range(n - 1)] + [Fraction(rng.randint(5, 30))]
        else:
            w = [Fraction(rng.randint(0, 1)) for _ in range(n)]
        if sum(w) == 0:
            w[0] = Fraction(1)
        verify_v_plus_semi_dual(n, adj, w)

    P7 = [0] * 7
    for i in range(7):
        for d in (1, 2, 4):
            P7[i] |= (1 << ((i + d) % 7))
    auts = [[(a * i + b) % 7 for i in range(7)] for a in (1, 2, 4) for b in range(7)]

    def canon_code(code):
        best = code
        for perm in auts:
            c2 = 0
            for i in range(7):
                st = (code >> (2 * i)) & 3
                c2 |= (st << (2 * perm[i]))
            if c2 < best:
                best = c2
        return best

    orbits = set()
    sf_cnt = 0
    nonsp_cnt = 0
    for code in range(1 << 14):
        adj = P7[:] + [0]
        has_in = False
        for i in range(7):
            st = (code >> (2 * i)) & 3
            if st & 1:
                adj[7] |= (1 << i)
            if st & 2:
                adj[i] |= (1 << 7)
                has_in = True
        if not has_in:
            continue
        sf_cnt += 1
        cands = [1 << u for u in range(8)]
        for i in range(7):
            if not (((adj[7] >> i) & 1) or ((adj[i] >> 7) & 1)):
                cands.append((1 << i) | (1 << 7))
        qks = []
        for mask in cands:
            n1 = mask
            for u in range(8):
                if (mask >> u) & 1:
                    n1 |= adj[u]
            n2 = n1
            for u in range(8):
                if (n1 >> u) & 1:
                    n2 |= adj[u]
            if n2 == 255:
                qks.append((mask, mask.bit_count(), n1))
        if find_strong_p_pair(8, qks) is None:
            nonsp_cnt += 1
            orbits.add(canon_code(code))
    assert sf_cnt == 16256 and nonsp_cnt == 799 and len(orbits) == 51
    for code in sorted(orbits):
        adj = P7[:] + [0]
        for i in range(7):
            st = (code >> (2 * i)) & 3
            if st & 1:
                adj[7] |= (1 << i)
            if st & 2:
                adj[i] |= (1 << 7)
        ok, _ = solve_fsp_exact(8, all_qks(8, adj), Fraction(9, 16))
        assert ok
    print("  PASS: 300/300 {v}+Semicomplete duals & 51/51 Aut(P7) non-SP orbits (all >= 9/16 exact Fraction).")


# ============================================================
# Gate 6: Target 3 — NEW Theorem 3.2 (All 16,256 SF N7*+v Strong-P + 150 n=8 SF FSP)
# ============================================================

def gate_6():
    print("[Gate 6] Verifying Target 3 NEW Theorem 3.2 (All 16,256 SF N7*+v Strong-P + 150 n=8 SF FSP)...")
    N7_l251 = [14, 52, 88, 82, 97, 13, 3]
    sf_cnt = 0
    nonsp_cnt = 0
    for code in range(1 << 14):
        adj = N7_l251[:] + [0]
        has_in = False
        for i in range(7):
            st = (code >> (2 * i)) & 3
            if st & 1:
                adj[7] |= (1 << i)
            if st & 2:
                adj[i] |= (1 << 7)
                has_in = True
        if not has_in:
            continue
        sf_cnt += 1
        found_sp = False
        q0_cands = [1 << 0]
        if not (((adj[7] >> 0) & 1) or ((adj[0] >> 7) & 1)):
            q0_cands.append((1 << 0) | (1 << 7))
        q4_cands = [1 << 4]
        if not (((adj[7] >> 4) & 1) or ((adj[4] >> 7) & 1)):
            q4_cands.append((1 << 4) | (1 << 7))
        for m1 in q0_cands:
            if not is_qk(8, adj, m1):
                continue
            c1 = m1 | adj[0] | (adj[7] if (m1 >> 7) & 1 else 0)
            for m2 in q4_cands:
                if not is_qk(8, adj, m2):
                    continue
                c2 = m2 | adj[4] | (adj[7] if (m2 >> 7) & 1 else 0)
                if (c1 | c2) == 255:
                    found_sp = True
                    break
            if found_sp:
                break
        if not found_sp:
            qks = all_qks(8, adj)
            if find_strong_p_pair(8, qks) is None:
                nonsp_cnt += 1
    assert sf_cnt == 16256 and nonsp_cnt == 0

    rng = random.Random(25406)
    T7_non2kp = [
        [6, 12, 112, 5, 43, 75, 27],
        [6, 28, 104, 49, 37, 67, 27],
        [14, 28, 104, 112, 37, 67, 19],
        [14, 52, 88, 98, 41, 69, 19],
    ]
    checked = 0
    for T in T7_non2kp:
        for _ in range(10):
            while True:
                adj = T[:] + [0]
                for i in range(7):
                    st = rng.randint(0, 3)
                    if st & 1:
                        adj[7] |= (1 << i)
                    if st & 2:
                        adj[i] |= (1 << 7)
                if is_sf(8, adj):
                    break
            ok, _ = solve_fsp_exact(8, all_qks(8, adj))
            assert ok
            checked += 1
    while checked < 150:
        adj = random_sf_digraph(rng, 8, p_arc=rng.choice([0.4, 0.55, 0.7]), oriented=(checked % 2 == 0))
        ok, _ = solve_fsp_exact(8, all_qks(8, adj))
        assert ok
        checked += 1
    print(f"  PASS: All {sf_cnt}/16256 SF N7*+v extensions Strong-P (0 non-SP) & {checked}/150 adversarial n=8 SF FSP.")


if __name__ == "__main__":
    gate_1()
    gate_2()
    gate_3()
    gate_4()
    gate_5()
    gate_6()
    print("\nALL 6/6 EXACT GATES PASSED (exit 0).")
