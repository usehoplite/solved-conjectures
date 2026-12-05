#!/usr/bin/env python3
"""
SQK Lane 272 — Exact Integer / fractions.Fraction Verification Suite.

Gates:
  1. Audit of Lane 270 Cor D.2 (4-colorable Two-OKP Strong-P) & Thm 2.1 (|H|<=4, arbitrary digons)
  2. Audit of Lane 270 Thm 2.2 (non-K5 |H|=5 Strong-P, arbitrary digons + Star-OKP CE + lemmas)
  3. Audit of Lane 270 Thm F1 (exact airtight scope, lambda=1/2 failure catch, & Repaired Thm F1' on 10v_2C_CE)
  4. Audit of Lane 270 Thm 3.1 (n=9 alpha=1 and alpha>=4 elimination, Split-Semicomplete I4 u S5 exact FSP)
  5. NEW Theorem 2.4 (Universal alpha_2(D) >= n - 3 / I u J u T (|T|<=3) Two-OKP / Thm D Strong-P)
  6. Target 2 (Pure-Math 6-Vertex Dichotomy on all 32,767 non-K6 graphs + Case A/B n=9 alpha=3 exact FSP)
  7. Target 3 (9v_2A_CE chi=8 refuting Strong-P for I u Two-OKP & OKP u Semicomplete + 5-colorable non-Two-OKP)
"""

import random
from fractions import Fraction


def is_sf(adj, n):
    in_seen = 0
    for u in range(n):
        in_seen |= adj[u]
    return in_seen == ((1 << n) - 1)


def is_indep(adj, mask, n):
    m = mask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        if adj[u] & mask:
            return False
    return True


def closed_out(adj, mask, n):
    c = mask
    m = mask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        c |= adj[u]
    return c


def is_qk(adj, qmask, n):
    if qmask == 0 or not is_indep(adj, qmask, n):
        return False
    c1 = closed_out(adj, qmask, n)
    c2 = closed_out(adj, c1, n)
    return c2 == ((1 << n) - 1)


def all_qks(adj, n):
    qks = []
    full = (1 << n) - 1

    def dfs(u, mask, forb):
        if u == n:
            if mask == 0:
                return
            c1 = closed_out(adj, mask, n)
            c2 = closed_out(adj, c1, n)
            if c2 == full:
                qks.append((mask, c1))
            return
        dfs(u + 1, mask, forb)
        if not ((forb >> u) & 1):
            nf = forb | adj[u]
            for i in range(u + 1, n):
                if (adj[i] >> u) & 1:
                    nf |= (1 << i)
            dfs(u + 1, mask | (1 << u), nf)

    dfs(0, 0, 0)
    return qks


def find_out_kernel(adj, mask, n):
    if mask == 0:
        return 0
    verts = [u for u in range(n) if (mask >> u) & 1]
    k = len(verts)
    for bits in range(1, 1 << k):
        km = 0
        for i in range(k):
            if (bits >> i) & 1:
                km |= (1 << verts[i])
        if not is_indep(adj, km, n):
            continue
        if (closed_out(adj, km, n) & mask) == mask:
            return km
    return None


def is_okp(adj, mask, n):
    sub = mask
    while sub:
        if find_out_kernel(adj, sub, n) is None:
            return False
        sub = (sub - 1) & mask
    return True


def is_twokp_full(adj, n):
    full = (1 << n) - 1
    okp = [False] * (full + 1)
    okp[0] = True
    for m in range(1, full + 1):
        sub_ok = True
        tmp = m
        while tmp:
            b = tmp & -tmp
            tmp ^= b
            if not okp[m ^ b]:
                sub_ok = False
                break
        if sub_ok:
            okp[m] = (find_out_kernel(adj, m, n) is not None)
    for m in range(1, 1 << (n - 1)):
        if okp[m] and okp[full ^ m]:
            return True, (m, full ^ m)
    return False, None


def satisfies_thm_d(adj, n):
    full = (1 << n) - 1
    for k in range(1, full):
        if not is_indep(adj, k, n):
            continue
        rem = full ^ closed_out(adj, k, n)
        if is_indep(adj, rem, n):
            return True, k
    return False, None


def constructive_thm_d_pair(adj, n, I_mask, K_mask):
    full = (1 << n) - 1
    H_mask = full ^ I_mask
    assert is_indep(adj, I_mask, n) and is_indep(adj, K_mask, n)
    assert (K_mask & H_mask) == K_mask
    assert (closed_out(adj, K_mask, n) & H_mask) == H_mask

    out_K = closed_out(adj, K_mask, n) ^ K_mask
    U = I_mask & ~out_K
    out_U = closed_out(adj, U, n) ^ U
    Q1 = (K_mask & ~out_U) | U

    K_U = K_mask & out_U
    M_and_I1 = (H_mask ^ K_mask) | (I_mask & out_K)
    Q0 = K_U
    tmp = M_and_I1
    while tmp:
        v = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        if (closed_out(adj, Q0, n) >> v) & 1:
            continue
        km = K_mask
        chosen = -1
        while km:
            u = (km & -km).bit_length() - 1
            km &= km - 1
            if (adj[u] >> v) & 1:
                chosen = u
                break
        assert chosen != -1
        Q0 |= (1 << chosen)

    assert is_qk(adj, Q0, n), "Thm D Q0** not a QK"
    assert is_qk(adj, Q1, n), "Thm D Q1 not a QK"
    assert (closed_out(adj, Q0, n) | closed_out(adj, Q1, n)) == full
    assert Q0.bit_count() + Q1.bit_count() <= n
    return Q0, Q1


def verify_twokp_strong_p(adj, n, B1, B2):
    full = (1 << n) - 1
    assert (B1 | B2) == full and (B1 & B2) == 0
    assert is_sf(adj, n)
    qks = all_qks(adj, n)
    for i in range(len(qks)):
        m1, c1 = qks[i]
        s1 = m1.bit_count()
        for j in range(i, len(qks)):
            m2, c2 = qks[j]
            if (c1 | c2) == full and s1 + m2.bit_count() <= n:
                return m1, m2
    raise AssertionError("Two-OKP SF digraph failed Strong-P!")


def chromatic_number(adj, n):
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    for k in range(1, n + 1):
        col = [-1] * n

        def dfs(u):
            if u == n:
                return True
            for c in range(k):
                if all(col[v] != c for v in range(u) if (undir[u] >> v) & 1):
                    col[u] = c
                    if dfs(u + 1):
                        return True
            col[u] = -1
            return False

        if dfs(0):
            return k
    return n


def alpha_num(adj, n):
    best = 1
    for m in range(1, 1 << n):
        c = m.bit_count()
        if c <= best:
            continue
        if is_indep(adj, m, n):
            best = c
    return best


def solve_fsp_exact(adj, n, fsp=True):
    qks = all_qks(adj, n)
    m = len(qks)
    num_vars = m + 1 + n + (1 if fsp else 0)
    A, b = [], []
    for v in range(n):
        row = [Fraction(0)] * num_vars
        for j, (qm, qc) in enumerate(qks):
            if (qc >> v) & 1:
                row[j] = Fraction(1)
        row[m] = Fraction(-1)
        row[m + 1 + v] = Fraction(-1)
        A.append(row)
        b.append(Fraction(0))
    row = [Fraction(1)] * m + [Fraction(0)] * (num_vars - m)
    A.append(row)
    b.append(Fraction(1))
    if fsp:
        row = [Fraction(0)] * num_vars
        for j, (qm, qc) in enumerate(qks):
            row[j] = Fraction(qm.bit_count())
        row[m + 1 + n] = Fraction(1)
        A.append(row)
        b.append(Fraction(n, 2))

    R = len(A)
    tot = num_vars + R
    tab = []
    for i in range(R):
        r = A[i] + [Fraction(0)] * R + [b[i]]
        r[num_vars + i] = Fraction(1)
        tab.append(r)
    obj = [Fraction(0)] * (tot + 1)
    for i in range(R):
        for c in range(tot + 1):
            obj[c] += tab[i][c]
    for i in range(R):
        obj[num_vars + i] = Fraction(0)
    basis = [num_vars + i for i in range(R)]

    def pivot(tab, obj, basis, pr, pc):
        piv = tab[pr][pc]
        tab[pr] = [x / piv for x in tab[pr]]
        for i in range(R):
            if i != pr and tab[i][pc] != 0:
                f = tab[i][pc]
                tab[i] = [tab[i][c] - f * tab[pr][c] for c in range(len(tab[i]))]
        if obj[pc] != 0:
            f = obj[pc]
            for c in range(len(obj)):
                obj[c] -= f * tab[pr][c]
        basis[pr] = pc

    def run(tab, obj, basis, max_col):
        while True:
            pc = next((c for c in range(max_col) if obj[c] > 0), -1)
            if pc == -1:
                break
            pr, best = -1, None
            for i in range(R):
                if tab[i][pc] > 0:
                    rat = tab[i][-1] / tab[i][pc]
                    if pr == -1 or rat < best or (rat == best and basis[i] < basis[pr]):
                        best = rat
                        pr = i
            if pr == -1:
                return None
            pivot(tab, obj, basis, pr, pc)
        return -obj[-1]

    if run(tab, obj, basis, tot) != 0:
        return None
    for i in range(R):
        if basis[i] >= num_vars:
            for c in range(num_vars):
                if tab[i][c] != 0:
                    pivot(tab, obj, basis, i, c)
                    break
    tab2 = [r[:num_vars] + [r[-1]] for r in tab]
    obj2 = [Fraction(0)] * (num_vars + 1)
    obj2[m] = Fraction(1)
    for i in range(R):
        if basis[i] == m:
            for c in range(num_vars + 1):
                obj2[c] -= tab2[i][c]
    return run(tab2, obj2, basis, num_vars)


def make_sf_colored(rng, n, colors, allow_digons=True, force_sink=False, disconnected=False):
    adj = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if colors[u] == colors[v]:
                continue
            if disconnected and (u < n // 2) != (v < n // 2):
                continue
            r = rng.randrange(4 if allow_digons else 3)
            if r == 1:
                adj[u] |= (1 << v)
            elif r == 2:
                adj[v] |= (1 << u)
            elif allow_digons and r == 3:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
    if force_sink:
        adj[0] = 0
    for v in range(n):
        if not any((adj[u] >> v) & 1 for u in range(n)):
            cands = [u for u in range(n) if u != v and colors[u] != colors[v]
                     and (not force_sink or u != 0)
                     and (not disconnected or (u < n // 2) == (v < n // 2))]
            if not cands:
                return None
            u = rng.choice(cands)
            adj[u] |= (1 << v)
    return adj if is_sf(adj, n) else None


def gate1():
    rng = random.Random(27201)
    pairs3 = [(0, 1), (0, 2), (1, 2)]
    non_okp_3 = []
    for code in range(64):
        adj = [0, 0, 0]
        has_digon = False
        is_sc = True
        for idx, (u, v) in enumerate(pairs3):
            st = (code >> (2 * idx)) & 3
            if st == 0:
                is_sc = False
            elif st == 1:
                adj[u] |= (1 << v)
            elif st == 2:
                adj[v] |= (1 << u)
            else:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
                has_digon = True
        if not is_okp(adj, 7, 3):
            non_okp_3.append((adj, has_digon, is_sc))
    assert len(non_okp_3) == 2
    assert all((not hd) and sc for _, hd, sc in non_okp_3)

    tested_4col = 0
    stats = {"digons": 0, "sinks": 0, "disconnected": 0}
    while tested_4col < 200:
        n = rng.choice([6, 7, 8, 9, 10])
        cols = [i % 4 for i in range(n)]
        rng.shuffle(cols)
        allow_d = (tested_4col % 2 == 0)
        force_s = (tested_4col % 5 == 0)
        disc = (tested_4col % 7 == 0 and n >= 8)
        if disc:
            cols = [0, 1, 2, 3] + [(i - 4) % 4 for i in range(4, n)]
        adj = make_sf_colored(rng, n, cols, allow_digons=allow_d, force_sink=force_s, disconnected=disc)
        if adj is None:
            continue
        B1 = sum(1 << u for u in range(n) if cols[u] in (0, 1))
        B2 = sum(1 << u for u in range(n) if cols[u] in (2, 3))
        assert is_okp(adj, B1, n) and is_okp(adj, B2, n)
        Q0, Q1 = verify_twokp_strong_p(adj, n, B1, B2)
        assert is_qk(adj, Q0, n) and is_qk(adj, Q1, n)
        if any(((adj[u] >> v) & 1) and ((adj[v] >> u) & 1) for u in range(n) for v in range(u + 1, n)):
            stats["digons"] += 1
        if any(adj[u] == 0 for u in range(n)):
            stats["sinks"] += 1
        if disc:
            stats["disconnected"] += 1
        tested_4col += 1

    tested_h4 = 0
    while tested_h4 < 150:
        h = rng.choice([2, 3, 4])
        k = rng.choice([2, 3, 4, 5])
        n = h + k
        adj = [0] * n
        for u in range(h):
            for v in range(u + 1, h):
                r = rng.randrange(4)
                if r == 1: adj[u] |= (1 << v)
                elif r == 2: adj[v] |= (1 << u)
                elif r == 3: adj[u] |= (1 << v); adj[v] |= (1 << u)
        for u in range(h):
            for v in range(h, n):
                r = rng.randrange(4)
                if r == 1: adj[u] |= (1 << v)
                elif r == 2: adj[v] |= (1 << u)
                elif r == 3: adj[u] |= (1 << v); adj[v] |= (1 << u)
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                u = rng.randrange(h) if v >= h else rng.choice([x for x in range(n) if x != v])
                adj[u] |= (1 << v)
        if not is_sf(adj, n):
            continue
        H_mask = (1 << h) - 1
        I_mask = ((1 << n) - 1) ^ H_mask
        good_a = next((a for a in range(h) if is_okp(adj, H_mask ^ (1 << a), n)), None)
        assert good_a is not None
        B1 = I_mask | (1 << good_a)
        B2 = H_mask ^ (1 << good_a)
        assert is_okp(adj, B1, n) and is_okp(adj, B2, n)
        verify_twokp_strong_p(adj, n, B1, B2)
        tested_h4 += 1

    print(f"[Gate 1 PASS] 3v Digon OKP Lemma (64/64 -> 2 ori C_3); Cor D.2 ({tested_4col}/200 4-colorable "
          f"Strong-P, {stats}); Thm 2.1 ({tested_h4}/150 |H|<=4 arbitrary-digon Two-OKP Strong-P).")


def gate2():
    rng = random.Random(27202)
    H_ce = [6, 20, 8, 3, 1]
    assert find_out_kernel(H_ce, 31, 5) is None
    assert all(not is_okp(H_ce, 31 ^ (1 << a), 5) for a in range(5))
    assert ((H_ce[2] >> 4) & 1) == 0 and ((H_ce[4] >> 2) & 1) == 0
    assert is_okp(H_ce, 31 ^ (1 << 2) ^ (1 << 4), 5)

    tested = 0
    subcases = {"thm_d": 0, "subA_pair": 0, "subB_star": 0, "has_digon": 0}
    while tested < 150:
        k = rng.choice([2, 3, 4])
        n = 5 + k
        adj = [0] * n
        force_c3 = (tested < 30)
        for u in range(5):
            for v in range(u + 1, 5):
                if (u, v) == (0, 1):
                    continue
                if force_c3 and u >= 2 and v >= 2:
                    continue
                if force_c3 and u in (0, 1) and v == 2:
                    if rng.randrange(2):
                        adj[2] |= (1 << u)
                    continue
                r = rng.randrange(4)
                if r == 1: adj[u] |= (1 << v)
                elif r == 2: adj[v] |= (1 << u)
                elif r == 3: adj[u] |= (1 << v); adj[v] |= (1 << u)
        if force_c3:
            adj[2] |= (1 << 3); adj[3] |= (1 << 4); adj[4] |= (1 << 2)
        for u in range(5):
            for v in range(5, n):
                r = rng.randrange(4)
                if r == 1: adj[u] |= (1 << v)
                elif r == 2: adj[v] |= (1 << u)
                elif r == 3: adj[u] |= (1 << v); adj[v] |= (1 << u)
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                u = rng.randrange(5) if v >= 5 else rng.choice([x for x in range(5, n)])
                adj[u] |= (1 << v)
        if not is_sf(adj, n):
            continue
        H_mask = 31
        I_mask = ((1 << n) - 1) ^ H_mask
        if any(((adj[u] >> v) & 1) and ((adj[v] >> u) & 1) for u in range(n) for v in range(u + 1, n)):
            subcases["has_digon"] += 1

        K_H = find_out_kernel(adj, H_mask, n)
        if K_H is not None:
            constructive_thm_d_pair(adj, n, I_mask, K_H)
            subcases["thm_d"] += 1
        else:
            T_mask = H_mask ^ (1 << 0) ^ (1 << 1)
            if is_okp(adj, T_mask, n):
                B1 = I_mask | (1 << 0) | (1 << 1)
                B2 = T_mask
                assert is_okp(adj, B1, n) and is_okp(adj, B2, n)
                verify_twokp_strong_p(adj, n, B1, B2)
                subcases["subA_pair"] += 1
            else:
                unbeaten = [x for x in (2, 3, 4) if not (((adj[0] >> x) & 1) or ((adj[1] >> x) & 1))]
                assert len(unbeaten) >= 1
                x = unbeaten[0]
                zs = [z for z in (2, 3, 4) if z != x and ((adj[z] >> x) & 1)]
                assert len(zs) == 1
                z = zs[0]
                B1 = I_mask | (1 << z)
                B2 = H_mask ^ (1 << z)
                assert is_okp(adj, B1, n) and is_okp(adj, B2, n)
                verify_twokp_strong_p(adj, n, B1, B2)
                subcases["subB_star"] += 1
        tested += 1

    for _ in range(100):
        k = rng.choice([2, 3, 4])
        n = k + 2
        adj = [0] * n
        adj[0] |= (1 << 1)
        adj[1] |= (1 << 0)
        for u in (0, 1):
            for v in range(2, n):
                r = rng.randrange(4)
                if r == 1: adj[u] |= (1 << v)
                elif r == 2: adj[v] |= (1 << u)
                elif r == 3: adj[u] |= (1 << v); adj[v] |= (1 << u)
        assert is_okp(adj, (1 << n) - 1, n)

    print(f"[Gate 2 PASS] Star-OKP CE [6,20,8,3,1] certified; full two-case Thm 2.2 ({tested}/150 "
          f"arbitrary-digon Strong-P: {subcases}); Digon-Plus-Independent OKP Lemma (100/100).")


def gate3():
    rng = random.Random(27203)
    w_fail = [0] * 10
    for i in range(7):
        for d in (1, 2, 4):
            w_fail[3 + i] |= (1 << (3 + (i + d) % 7))
    for m in range(3, 10):
        w_fail[2] |= (1 << m)
        w_fail[m] |= (1 << 0)
    w_fail[1] |= (1 << 0) | (1 << 2)
    w_fail[0] |= (1 << 2)
    for m in (3, 4, 6):
        w_fail[m] |= (1 << 1)
    assert is_sf(w_fail, 10)
    assert not is_indep(w_fail, (1 << 3) | (1 << 1), 10)

    cov_half = [Fraction(0)] * 10
    cov_one = [Fraction(0)] * 10
    exp_one = Fraction(0)
    for q in range(3, 10):
        q1 = 1 << q
        q2 = q1 | (0 if ((w_fail[q] >> 1) & 1) else (1 << 1))
        assert is_qk(w_fail, q1, 10) and is_qk(w_fail, q2, 10)
        c1 = closed_out(w_fail, q1, 10)
        c2 = closed_out(w_fail, q2, 10)
        for v in range(10):
            if (c1 >> v) & 1: cov_half[v] += Fraction(1, 14)
            if (c2 >> v) & 1:
                cov_half[v] += Fraction(1, 14)
                cov_one[v] += Fraction(1, 7)
        exp_one += Fraction(q2.bit_count(), 7)
    assert cov_half[2] == Fraction(2, 7) < Fraction(1, 2)
    assert min(cov_one) == Fraction(4, 7) >= Fraction(1, 2)
    assert exp_one == Fraction(11, 7) <= Fraction(5)

    ce10 = [0] * 10
    for i in range(7):
        for d in (1, 2, 4):
            ce10[3 + i] |= (1 << (3 + (i + d) % 7))
    for m in range(3, 10):
        ce10[2] |= (1 << m)
    ce10[1] |= (1 << 0) | (1 << 2)
    ce10[0] |= (1 << 2)
    for m in (3, 4, 6):
        ce10[m] |= (1 << 1)
    assert is_sf(ce10, 10)
    qks_ce10 = all_qks(ce10, 10)
    qks_in_R = [m for m, _ in qks_ce10 if (m & ~7) == 0]
    assert qks_in_R == [1 << 1]
    full10 = (1 << 10) - 1
    assert not any((qks_ce10[i][1] | qks_ce10[j][1]) == full10
                   for i in range(len(qks_ce10)) for j in range(i, len(qks_ce10)))
    assert solve_fsp_exact(ce10, 10, fsp=True) == Fraction(4, 7)

    cov_ce10 = [Fraction(0)] * 10
    exp_ce10 = Fraction(0)
    for q in range(3, 10):
        q_shift = (1 << q) | (0 if ((ce10[q] >> 1) & 1) else (1 << 1))
        assert is_qk(ce10, q_shift, 10)
        c = closed_out(ce10, q_shift, 10)
        for v in range(10):
            if (c >> v) & 1: cov_ce10[v] += Fraction(1, 7)
        exp_ce10 += Fraction(q_shift.bit_count(), 7)
    assert min(cov_ce10) == Fraction(4, 7) and exp_ce10 == Fraction(11, 7) <= Fraction(5)

    for _ in range(50):
        adj = [0] * 10
        for i in range(7):
            for d in (1, 2, 4):
                adj[3 + i] |= (1 << (3 + (i + d) % 7))
        for m in range(3, 10):
            adj[2] |= (1 << m)
            adj[m] |= (1 << 0)
        adj[1] |= (1 << 0) | (1 << 2)
        adj[0] |= (1 << 1) | (1 << 2)
        for m in range(3, 10):
            if rng.randrange(2):
                adj[m] |= (1 << 2)
        assert is_sf(adj, 10)
        cov = [Fraction(0)] * 10
        exp_sz = Fraction(0)
        for q in range(3, 10):
            q1 = 1 << q
            q2 = q1 | (1 << 1)
            assert is_qk(adj, q1, 10) and is_qk(adj, q2, 10)
            c1, c2 = closed_out(adj, q1, 10), closed_out(adj, q2, 10)
            for v in range(10):
                if (c1 >> v) & 1: cov[v] += Fraction(1, 14)
                if (c2 >> v) & 1: cov[v] += Fraction(1, 14)
            exp_sz += Fraction(q1.bit_count() + q2.bit_count(), 14)
        assert min(cov) >= Fraction(1, 2) and exp_sz <= Fraction(5)

    for _ in range(100):
        adj = [0] * 10
        for i in range(7):
            for d in (1, 2, 4):
                adj[3 + i] |= (1 << (3 + (i + d) % 7))
        for m in range(3, 10):
            adj[2] |= (1 << m)
        adj[1] |= (1 << 0) | (1 << 2)
        adj[0] |= (1 << 2)
        for m in rng.sample(range(3, 10), rng.choice([1, 2, 3])):
            adj[m] |= (1 << 1)
        for m in range(3, 10):
            if rng.randrange(2): adj[m] |= (1 << 0)
            if rng.randrange(2): adj[m] |= (1 << 2)
        assert is_sf(adj, 10)
        cov = [Fraction(0)] * 10
        exp_sz = Fraction(0)
        for q in range(3, 10):
            q_s = (1 << q) | (0 if ((adj[q] >> 1) & 1) else (1 << 1))
            assert is_qk(adj, q_s, 10)
            c = closed_out(adj, q_s, 10)
            for v in range(10):
                if (c >> v) & 1: cov[v] += Fraction(1, 7)
            exp_sz += Fraction(q_s.bit_count(), 7)
        assert min(cov) >= Fraction(4, 7) and exp_sz <= Fraction(5)

    print("[Gate 3 PASS] Thm F1 audit: W_F1_fail lambda=1/2 fails at cov[2]=2/7<1/2; "
          "10v_2C_CE certified (Strong-P=False, only {1} in R, exact t*=4/7); "
          "Airtight F1 (50/50) & Repaired F1' lambda=1 (100/100 + 10v_2C_CE at 4/7) PASS.")


def gate4():
    rng = random.Random(27204)
    min_t = Fraction(1)
    for t in range(60):
        adj = [0] * 9
        for u in range(5):
            for v in range(u + 1, 5):
                if t >= 30 and rng.randrange(3) == 0:
                    adj[u] |= (1 << v); adj[v] |= (1 << u)
                elif rng.randrange(2) == 0:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        for u in range(5):
            for v in range(5, 9):
                r = rng.randrange(4 if t >= 30 else 3)
                if r == 1: adj[u] |= (1 << v)
                elif r == 2: adj[v] |= (1 << u)
                elif r == 3: adj[u] |= (1 << v); adj[v] |= (1 << u)
        for v in range(9):
            if not any((adj[u] >> v) & 1 for u in range(9)):
                u = rng.randrange(5) if v >= 5 else rng.choice([x for x in range(9) if x != v])
                adj[u] |= (1 << v)
        assert is_sf(adj, 9)
        t_opt = solve_fsp_exact(adj, 9, fsp=True)
        assert t_opt >= Fraction(5, 9)
        if t_opt < min_t:
            min_t = t_opt
    print(f"[Gate 4 PASS] Thm 3.1 n=9 Split-Semicomplete I4 u S5 (60/60 exact Fraction Simplex, min t*={min_t} >= 5/9).")


def gate5():
    rng = random.Random(27205)
    tested = 0
    cases = {"thm_d": 0, "okp_T": 0, "c3_source": 0, "digons": 0}
    while tested < 200:
        sz_I = rng.choice([1, 2, 3, 4])
        sz_J = rng.choice([1, 2, 3, 4])
        sz_T = rng.choice([2, 3])
        n = sz_I + sz_J + sz_T
        if n > 10:
            continue
        adj = [0] * n
        I_verts = list(range(0, sz_I))
        J_verts = list(range(sz_I, sz_I + sz_J))
        T_verts = list(range(sz_I + sz_J, n))
        I_mask = sum(1 << u for u in I_verts)
        J_mask = sum(1 << u for u in J_verts)
        T_mask = sum(1 << u for u in T_verts)

        if sz_T == 3 and tested % 2 == 0:
            a, b, c = T_verts
            adj[a] |= (1 << b); adj[b] |= (1 << c); adj[c] |= (1 << a)
        else:
            for i in range(sz_T):
                for j in range(i + 1, sz_T):
                    u, v = T_verts[i], T_verts[j]
                    r = rng.randrange(4)
                    if r == 1: adj[u] |= (1 << v)
                    elif r == 2: adj[v] |= (1 << u)
                    elif r == 3: adj[u] |= (1 << v); adj[v] |= (1 << u)
        for u in range(n):
            for v in range(u + 1, n):
                if (u in I_verts and v in I_verts) or (u in J_verts and v in J_verts):
                    continue
                if u in T_verts and v in T_verts:
                    continue
                r = rng.randrange(4)
                if r == 1: adj[u] |= (1 << v)
                elif r == 2: adj[v] |= (1 << u)
                elif r == 3: adj[u] |= (1 << v); adj[v] |= (1 << u)
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                cands = [u for u in range(n) if u != v
                         and not (u in I_verts and v in I_verts)
                         and not (u in J_verts and v in J_verts)
                         and not (sz_T == 3 and tested % 2 == 0 and u in T_verts and v in T_verts)]
                adj[rng.choice(cands)] |= (1 << v)
        if not is_sf(adj, n):
            continue
        if any(((adj[u] >> v) & 1) and ((adj[v] >> u) & 1) for u in range(n) for v in range(u + 1, n)):
            cases["digons"] += 1

        K_JT = find_out_kernel(adj, J_mask | T_mask, n)
        if K_JT is not None:
            constructive_thm_d_pair(adj, n, I_mask, K_JT)
            cases["thm_d"] += 1
        elif is_okp(adj, T_mask, n):
            assert is_okp(adj, I_mask | J_mask, n)
            verify_twokp_strong_p(adj, n, I_mask | J_mask, T_mask)
            cases["okp_T"] += 1
        else:
            unbeaten = [x for x in T_verts if not any((adj[j] >> x) & 1 for j in J_verts)]
            assert len(unbeaten) >= 1
            x = unbeaten[0]
            zs = [z for z in T_verts if z != x and ((adj[z] >> x) & 1)]
            assert len(zs) == 1
            z = zs[0]
            B1 = I_mask | (1 << z)
            B2 = (J_mask | T_mask) ^ (1 << z)
            assert is_okp(adj, B1, n) and is_okp(adj, B2, n)
            verify_twokp_strong_p(adj, n, B1, B2)
            cases["c3_source"] += 1
        tested += 1

    print(f"[Gate 5 PASS] NEW Thm 2.4 (alpha_2 >= n-3 / I u J u T Strong-P): {tested}/200 PASS ({cases}).")


def gate6():
    pairs6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    chi_le_4 = 0
    chi_5_omega_5 = 0
    for g in range((1 << 15) - 1):
        undir = [0] * 6
        for k, (u, v) in enumerate(pairs6):
            if (g >> k) & 1:
                undir[u] |= (1 << v); undir[v] |= (1 << u)
        non_edges = [(u, v) for k, (u, v) in enumerate(pairs6) if not ((g >> k) & 1)]
        common = set(range(6))
        for u, v in non_edges:
            common &= {u, v}
        if common:
            chi_5_omega_5 += 1
        else:
            assert chromatic_number(undir, 6) <= 4
            chi_le_4 += 1
    assert chi_le_4 + chi_5_omega_5 == 32767

    caseA_wits = [
        [142, 52, 472, 274, 225, 140, 35, 10, 35],
        [78, 244, 184, 306, 481, 128, 0, 9, 7],
        [390, 108, 472, 49, 451, 276, 41, 42, 10],
    ]
    caseA_res = []
    for adj in caseA_wits:
        assert is_sf(adj, 9)
        assert alpha_num(adj, 9) == 3
        assert not is_twokp_full(adj, 9)[0]
        assert not satisfies_thm_d(adj, 9)[0]
        qks = all_qks(adj, 9)
        assert any((qks[i][1] | qks[j][1]) == 511 and qks[i][0].bit_count() + qks[j][0].bit_count() <= 9
                   for i in range(len(qks)) for j in range(i, len(qks)))
        t_opt = solve_fsp_exact(adj, 9, fsp=True)
        assert t_opt >= Fraction(1, 2)
        caseA_res.append((chromatic_number(adj, 9), len(qks), str(t_opt)))

    rng = random.Random(27206)
    h6_w4 = [10, 44, 33, 16, 3, 1]
    r5 = [6, 12, 24, 17, 3]
    min_t_AB = Fraction(1)
    for idx in range(60):
        adj = [0] * 9
        if idx < 30:
            for i in range(5): adj[i] = r5[i]
            for u in range(1, 5):
                r = rng.randrange(4 if idx >= 15 else 3)
                if r == 1: adj[u] |= (1 << 5)
                elif r == 2: adj[5] |= (1 << u)
                elif r == 3: adj[u] |= (1 << 5); adj[5] |= (1 << u)
            for u in range(6):
                for v in range(6, 9):
                    r = rng.randrange(4 if idx >= 15 else 3)
                    if r == 1: adj[u] |= (1 << v)
                    elif r == 2: adj[v] |= (1 << u)
                    elif r == 3: adj[u] |= (1 << v); adj[v] |= (1 << u)
        else:
            for i in range(6): adj[i] = h6_w4[i]
            for u in range(6):
                for v in range(6, 9):
                    r = rng.randrange(4 if idx >= 45 else 3)
                    if r == 1: adj[u] |= (1 << v)
                    elif r == 2: adj[v] |= (1 << u)
                    elif r == 3: adj[u] |= (1 << v); adj[v] |= (1 << u)
        for v in range(9):
            if not any((adj[u] >> v) & 1 for u in range(9)):
                u = rng.randrange(6) if v >= 6 else rng.choice([x for x in range(6, 9)])
                adj[u] |= (1 << v)
        assert is_sf(adj, 9)
        t_opt = solve_fsp_exact(adj, 9, fsp=True)
        assert t_opt >= Fraction(1, 2)
        if t_opt < min_t_AB:
            min_t_AB = t_opt

    print(f"[Gate 6 PASS] Pure-Math 6v Dichotomy (32,767/32,767: chi<=4={chi_le_4}, chi=omega=5={chi_5_omega_5}); "
          f"3 Case A non-Two-OKP/non-Thm-D alpha=3 wits {caseA_res}; 60/60 Case A/B exact FSP (min t*={min_t_AB}).")


def gate7():
    adj9 = [14, 168, 98, 292, 1, 449, 283, 93, 135]
    assert is_sf(adj9, 9)
    assert alpha_num(adj9, 9) == 2
    assert chromatic_number(adj9, 9) == 8
    qks9 = all_qks(adj9, 9)
    assert len(qks9) == 11
    assert not any((qks9[i][1] | qks9[j][1]) == 511 for i in range(len(qks9)) for j in range(i, len(qks9)))
    assert solve_fsp_exact(adj9, 9, fsp=True) == Fraction(4, 7)
    assert is_okp(adj9, 140, 9) and is_okp(adj9, 369, 9) and (140 | 369 | (1 << 1)) == 511
    S_verts = [1, 2, 3, 6]
    for i in range(4):
        for j in range(i + 1, 4):
            u, v = S_verts[i], S_verts[j]
            assert ((adj9[u] >> v) & 1) or ((adj9[v] >> u) & 1)
    assert is_okp(adj9, 511 ^ sum(1 << u for u in S_verts), 9)

    wits_5col = [
        ("3,2,2,1,1", [200, 56, 320, 164, 101, 129, 392, 278, 59]),
        ("3,3,1,1,1", [384, 336, 152, 67, 193, 257, 165, 298, 92]),
        ("2,2,2,2,1", [156, 392, 82, 176, 450, 71, 265, 292, 45]),
    ]
    wits_info = []
    for label, adj in wits_5col:
        assert is_sf(adj, 9)
        assert chromatic_number(adj, 9) == 5
        assert not is_twokp_full(adj, 9)[0]
        td, _ = satisfies_thm_d(adj, 9)
        if label == "3,3,1,1,1":
            assert td
        qks = all_qks(adj, 9)
        assert any((qks[i][1] | qks[j][1]) == 511 and qks[i][0].bit_count() + qks[j][0].bit_count() <= 9
                   for i in range(len(qks)) for j in range(i, len(qks)))
        t_opt = solve_fsp_exact(adj, 9, fsp=True)
        assert t_opt >= Fraction(1, 2)
        wits_info.append((label, f"ThmD={td}", f"t*={t_opt}"))

    rng = random.Random(27207)
    min_t_5 = Fraction(1)
    for idx in range(50):
        cols = [0, 0, 1, 1, 2, 2, 3, 3, 4] if idx < 25 else [0, 0, 0, 1, 1, 2, 2, 3, 4]
        adj = make_sf_colored(rng, 9, cols, allow_digons=(idx % 2 == 1))
        assert adj is not None
        qks = all_qks(adj, 9)
        assert any((qks[i][1] | qks[j][1]) == 511 and qks[i][0].bit_count() + qks[j][0].bit_count() <= 9
                   for i in range(len(qks)) for j in range(i, len(qks)))
        t_opt = solve_fsp_exact(adj, 9, fsp=True)
        assert t_opt >= Fraction(1, 2)
        if t_opt < min_t_5:
            min_t_5 = t_opt

    print(f"[Gate 7 PASS] 9v_2A_CE (chi=8, t*=4/7) refutes Strong-P for BOTH (I u Two-OKP) & (OKP u Semicomplete); "
          f"3 5-col non-Two-OKP wits {wits_info}; 50/50 5-colorable Strong-P & FSP (min t*={min_t_5}).")


if __name__ == "__main__":
    gate1()
    gate2()
    gate3()
    gate4()
    gate5()
    gate6()
    gate7()
    print("\nALL 7/7 EXACT VERIFICATION GATES PASSED (EXIT 0).")
