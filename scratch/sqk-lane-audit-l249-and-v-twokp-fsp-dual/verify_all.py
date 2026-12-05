#!/usr/bin/env python3
"""
Exact integer / fractions.Fraction verification suite for SQK Lane 251:
  - Gate 1: Independent audit of Lane 249 Thm 3.1 (Quantitative Semicomplete FSP)
  - Gate 2: Independent audit of Lane 249 Thm 3.2 (VT FSP), M1-Peeling Lemma, & Thm 3.3 ({v} u Two-KP)
  - Gate 3: NEW Thm 2.1 (Exact non-semicomplete n=7 Two-KP classification & universal n<=7 SF FSP)
  - Gate 4: NEW Thms 2.2-2.4 (Universal 1-Covering Strong-P, LP-dual 4-QK bound, & n=8 SF FSP)
  - Gate 5: NEW Thms 3.A & 3.A' (Unconditional digon d^+=1 & conditional oriented d^+=1 3-cycle FSP lifts)
  - Gate 6: NEW Thm 3.B (FSP/WLQK/SQK hierarchy, weighted sink-attachment duality, & kernel substitution)
"""

import random
from fractions import Fraction
from itertools import combinations, product


# ---------------------------------------------------------------------------
# Core Digraph & Exact Fraction LP Utilities
# ---------------------------------------------------------------------------

def in_neighbors(n, adj):
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    return in_adj

def is_sf(n, adj):
    in_adj = in_neighbors(n, adj)
    return all(in_adj[v] != 0 for v in range(n))

def is_semicomplete(n, adj):
    for i in range(n):
        for j in range(i + 1, n):
            if not (((adj[i] >> j) & 1) or ((adj[j] >> i) & 1)):
                return False
    return True

def cov1_mask(n, adj, q):
    c = q
    tmp = q
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        c |= adj[u]
        tmp ^= lsb
    return c

def cov2_mask(n, adj, q):
    c1 = cov1_mask(n, adj, q)
    c2 = c1
    tmp = c1
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        c2 |= adj[u]
        tmp ^= lsb
    return c2

def all_qks(n, adj):
    full = (1 << n) - 1
    in_adj = in_neighbors(n, adj)
    both = [adj[u] | in_adj[u] | (1 << u) for u in range(n)]
    qks = []
    def dfs(start, cur, avail, cov1):
        cov2 = cov1
        m = cov1
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            cov2 |= adj[u]
            m ^= lsb
        if cov2 == full:
            qks.append(cur)
        m = avail
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            if u < start:
                continue
            dfs(u + 1, cur | (1 << u), avail & ~both[u], cov1 | (1 << u) | adj[u])
    dfs(0, 0, full, 0)
    return qks

def solve_fsp_exact(n, adj, qks=None, size_cap=None):
    if qks is None:
        qks = all_qks(n, adj)
    if not qks:
        return Fraction(-1), None
    if size_cap is None:
        size_cap = Fraction(n, 2)
    m = len(qks)
    cov1 = [cov1_mask(n, adj, q) for q in qks]
    sizes = [q.bit_count() for q in qks]

    q0 = None
    for i, sz in enumerate(sizes):
        if Fraction(sz) <= size_cap:
            q0 = i
            break
    if q0 is None:
        return Fraction(-1), None

    num_vars = m + 1 + n + 1
    nrows = n + 2
    ncols = num_vars
    tab = [[Fraction(0)] * (ncols + 1) for _ in range(nrows + 1)]
    for v in range(n):
        for i in range(m):
            if (cov1[i] >> v) & 1:
                tab[v][i] = Fraction(-1)
        tab[v][m] = Fraction(1)
        tab[v][m + 1 + v] = Fraction(1)
    for i in range(m):
        tab[n][i] = Fraction(sizes[i])
    tab[n][m + 1 + n] = Fraction(1)
    tab[n][ncols] = size_cap
    for i in range(m):
        tab[n + 1][i] = Fraction(1)
    tab[n + 1][ncols] = Fraction(1)
    tab[nrows][m] = Fraction(-1)

    basis = [m + 1 + v for v in range(n)] + [m + 1 + n, q0]
    for r in range(nrows + 1):
        if r == n + 1:
            continue
        factor = tab[r][q0]
        if factor != 0:
            for c in range(ncols + 1):
                tab[r][c] -= factor * tab[n + 1][c]

    while True:
        enter = -1
        for c in range(ncols):
            if tab[nrows][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        min_ratio = None
        for r in range(nrows):
            if tab[r][enter] > 0:
                ratio = tab[r][ncols] / tab[r][enter]
                if leave == -1 or ratio < min_ratio or (ratio == min_ratio and basis[r] < basis[leave]):
                    min_ratio = ratio
                    leave = r
        if leave == -1:
            break
        piv = tab[leave][enter]
        for c in range(ncols + 1):
            tab[leave][c] /= piv
        for r in range(nrows + 1):
            if r == leave:
                continue
            factor = tab[r][enter]
            if factor != 0:
                for c in range(ncols + 1):
                    tab[r][c] -= factor * tab[leave][c]
        basis[leave] = enter

    t_opt = tab[nrows][ncols]
    sol = {}
    for r in range(nrows):
        b = basis[r]
        if b < m and tab[r][ncols] > 0:
            sol[qks[b]] = tab[r][ncols]
    return t_opt, sol

def verify_fsp_dist(n, adj, mu, min_cov_req=Fraction(1, 2)):
    assert sum(mu.values()) == 1, f"Probabilities sum to {sum(mu.values())}"
    full = (1 << n) - 1
    exp_sz = Fraction(0)
    cov = [Fraction(0)] * n
    for q, p in mu.items():
        assert p > 0
        for u in range(n):
            if (q >> u) & 1:
                assert (q & adj[u]) == 0, "Not independent"
        assert cov2_mask(n, adj, q) == full, "Not a QK"
        exp_sz += p * q.bit_count()
        c1 = cov1_mask(n, adj, q)
        for v in range(n):
            if (c1 >> v) & 1:
                cov[v] += p
    assert exp_sz <= Fraction(n, 2), f"E|Q|={exp_sz} > {n}/2"
    assert min(cov) >= min_cov_req, f"min cov={min(cov)} < {min_cov_req}"
    return exp_sz, min(cov)

def is_okp_mask(n, adj, mask):
    verts = [i for i in range(n) if (mask >> i) & 1]
    k = len(verts)
    if k <= 2:
        return True
    sub_adj = [0] * k
    for i, u in enumerate(verts):
        for j, v in enumerate(verts):
            if (adj[u] >> v) & 1:
                sub_adj[i] |= (1 << j)
    sub_both = [0] * k
    for i in range(k):
        for j in range(k):
            if ((sub_adj[i] >> j) & 1) or ((sub_adj[j] >> i) & 1):
                sub_both[i] |= (1 << j)
        sub_both[i] |= (1 << i)
    indep = [0]
    for i in range(k):
        new_ind = []
        for s in indep:
            if (s & sub_both[i]) == 0:
                new_ind.append(s | (1 << i))
        indep.extend(new_ind)
    has_kern = [False] * (1 << k)
    for K in indep:
        if K == 0:
            continue
        dom = K
        tmp = K
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            dom |= sub_adj[u]
            tmp ^= lsb
        extra = dom & ~K
        s = extra
        while True:
            has_kern[K | s] = True
            if s == 0:
                break
            s = (s - 1) & extra
    return all(has_kern[1:])

def find_two_kp_partition(n, adj, subset_mask=None):
    if subset_mask is None:
        subset_mask = (1 << n) - 1
    verts = [i for i in range(n) if (subset_mask >> i) & 1]
    k = len(verts)
    if k == 0:
        return 0, 0
    if k <= 2:
        return subset_mask, 0
    okp_cache = {}
    def okp(m):
        if m not in okp_cache:
            okp_cache[m] = is_okp_mask(n, adj, m)
        return okp_cache[m]
    v0 = verts[0]
    rest = verts[1:]
    for bits in range(1 << (k - 1)):
        a = 1 << v0
        for idx, u in enumerate(rest):
            if (bits >> idx) & 1:
                a |= (1 << u)
        b = subset_mask ^ a
        if okp(a) and okp(b):
            return a, b
    return None

def make_circulant(n, shifts):
    adj = [0] * n
    for i in range(n):
        for d in shifts:
            adj[i] |= (1 << ((i + d) % n))
    return adj

def make_p7():
    return make_circulant(7, (1, 2, 4))

def random_okp_adj(k, rng, p_arc=0.45):
    mode = rng.choice(['acyc', 'bip', 'sym'])
    adj = [0] * k
    if mode == 'acyc':
        perm = list(range(k))
        rng.shuffle(perm)
        for i in range(k):
            for j in range(i + 1, k):
                if rng.random() < p_arc:
                    adj[perm[i]] |= (1 << perm[j])
    elif mode == 'bip':
        side = [rng.randint(0, 1) for _ in range(k)]
        for i in range(k):
            for j in range(k):
                if side[i] != side[j] and rng.random() < p_arc:
                    adj[i] |= (1 << j)
    else:
        for i in range(k):
            for j in range(i + 1, k):
                if rng.random() < p_arc:
                    adj[i] |= (1 << j)
                    adj[j] |= (1 << i)
    return adj

def find_strong_p_pair(n, adj, subset_mask=None):
    if subset_mask is None:
        subset_mask = (1 << n) - 1
    verts = [i for i in range(n) if (subset_mask >> i) & 1]
    k = len(verts)
    sub_adj = [0] * k
    for i, u in enumerate(verts):
        for j, v in enumerate(verts):
            if (adj[u] >> v) & 1:
                sub_adj[i] |= (1 << j)
    qks = all_qks(k, sub_adj)
    full = (1 << k) - 1
    cov1 = [cov1_mask(k, sub_adj, q) for q in qks]
    for i in range(len(qks)):
        for j in range(i, len(qks)):
            if (qks[i] & qks[j]) == 0 and (cov1[i] | cov1[j]) == full:
                q1 = sum(1 << verts[b] for b in range(k) if (qks[i] >> b) & 1)
                q2 = sum(1 << verts[b] for b in range(k) if (qks[j] >> b) & 1)
                return q1, q2
    for i in range(len(qks)):
        for j in range(i, len(qks)):
            if qks[i].bit_count() + qks[j].bit_count() <= k and (cov1[i] | cov1[j]) == full:
                q1 = sum(1 << verts[b] for b in range(k) if (qks[i] >> b) & 1)
                q2 = sum(1 << verts[b] for b in range(k) if (qks[j] >> b) & 1)
                return q1, q2
    return None


# ---------------------------------------------------------------------------
# Gate 1: Audit of Lane 249 Theorem 3.1 (Quantitative Semicomplete FSP)
# ---------------------------------------------------------------------------

def gate1_audit_thm31():
    rng = random.Random(2511)
    dual_checks = 0
    for trial in range(200):
        n = rng.randint(2, 12)
        adj = [0] * n
        p_dig = rng.choice([0.0, 0.25, 0.5])
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < p_dig:
                    adj[i] |= (1 << j)
                    adj[j] |= (1 << i)
                elif rng.random() < 0.5:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        assert is_semicomplete(n, adj)
        w = [Fraction(rng.randint(0, 10), rng.randint(1, 5)) for _ in range(n)]
        if sum(w) == 0:
            w[0] = Fraction(1)
        W_tot = sum(w)
        best_k = max(
            range(n),
            key=lambda u: (
                sum(w[v] for v in range(n) if v == u or ((adj[u] >> v) & 1)),
                1 + adj[u].bit_count(),
            ),
        )
        assert cov2_mask(n, adj, 1 << best_k) == (1 << n) - 1
        wnk = sum(w[v] for v in range(n) if v == best_k or ((adj[best_k] >> v) & 1))
        assert wnk >= Fraction(n + 1, 2 * n) * W_tot
        dual_checks += 1

    primal_checks = 0
    for trial in range(60):
        n = rng.randint(2, 9)
        adj = [0] * n
        p_dig = rng.choice([0.0, 0.2, 0.4])
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p_dig:
                    adj[i] |= (1 << j)
                    adj[j] |= (1 << i)
                elif rng.random() < 0.5:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        kings = [1 << u for u in range(n) if cov2_mask(n, adj, 1 << u) == (1 << n) - 1]
        t_opt, mu = solve_fsp_exact(n, adj, qks=kings)
        assert t_opt >= Fraction(n + 1, 2 * n), f"Failed bound on n={n}: {t_opt}"
        exp_sz, min_cov = verify_fsp_dist(n, adj, mu, min_cov_req=Fraction(n + 1, 2 * n))
        assert exp_sz == Fraction(1)
        primal_checks += 1

    for n, shifts in [(3, (1,)), (5, (1, 2)), (7, (1, 2, 4)), (9, (1, 2, 3, 4))]:
        adj = make_circulant(n, shifts)
        kings = [1 << u for u in range(n) if cov2_mask(n, adj, 1 << u) == (1 << n) - 1]
        t_opt, _ = solve_fsp_exact(n, adj, qks=kings)
        assert t_opt == Fraction(n + 1, 2 * n)

    print(f"[Gate 1 PASS] Audit Lane 249 Thm 3.1: {dual_checks} exact Fraction dual + {primal_checks} primal king FSP checks + odd sharpness (n=3,5,7,9) PASS.")


# ---------------------------------------------------------------------------
# Gate 2: Audit of Lane 249 Thm 3.2 (VT), M1-Peeling Lemma, & Thm 3.3
# ---------------------------------------------------------------------------

def gate2_audit_thm32_m1_thm33():
    vt_cases = [
        ("C3", 3, make_circulant(3, (1,))),
        ("C5", 5, make_circulant(5, (1,))),
        ("C7", 7, make_circulant(7, (1,))),
        ("T5", 5, make_circulant(5, (1, 2))),
        ("P7", 7, make_p7()),
        ("C7(1,2,3)", 7, make_circulant(7, (1, 2, 3))),
        ("C8(1,3)", 8, make_circulant(8, (1, 3))),
        ("C9(1,2,4)", 9, make_circulant(9, (1, 2, 4))),
        ("P11", 11, make_circulant(11, (1, 3, 4, 5, 9))),
        ("C3[C3,C3,C3]", 9, None),
    ]
    c333 = [0] * 9
    for a in range(3):
        for b in range(3):
            u = 3 * a + b
            c333[u] |= (1 << (3 * a + (b + 1) % 3))
            for b2 in range(3):
                c333[u] |= (1 << (3 * ((a + 1) % 3) + b2))
    vt_cases[-1] = ("C3[C3,C3,C3]", 9, c333)

    for name, n, adj in vt_cases:
        if n == 11:
            q0 = 1
        else:
            qks = all_qks(n, adj)
            q0 = max(qks, key=lambda q: cov1_mask(n, adj, q).bit_count())
        assert 2 * q0.bit_count() <= n
        assert 2 * cov1_mask(n, adj, q0).bit_count() >= n
        mu = {}
        if name == "C3[C3,C3,C3]":
            for da in range(3):
                for db in range(3):
                    q_rot = 0
                    for a in range(3):
                        for b in range(3):
                            if (q0 >> (3 * a + b)) & 1:
                                q_rot |= (1 << (3 * ((a + da) % 3) + ((b + db) % 3)))
                    mu[q_rot] = mu.get(q_rot, Fraction(0)) + Fraction(1, 9)
        else:
            for shift in range(n):
                q_rot = 0
                for i in range(n):
                    if (q0 >> i) & 1:
                        q_rot |= (1 << ((i + shift) % n))
                mu[q_rot] = mu.get(q_rot, Fraction(0)) + Fraction(1, n)
        verify_fsp_dist(n, adj, mu)

    rng = random.Random(2512)
    m1_checked = 0
    for trial in range(120):
        core_n = rng.randint(4, 6)
        add_k = rng.randint(1, 4)
        n = core_n + add_k
        adj = [0] * n
        for i in range(core_n):
            for j in range(core_n):
                if i != j and rng.random() < 0.45:
                    adj[i] |= (1 << j)
        for v in range(core_n, n):
            mode = rng.choice(['dm1', 'dp1', 'sink', 'src'])
            if mode == 'dm1':
                u = rng.randrange(v)
                adj[u] |= (1 << v)
                for w in range(v):
                    if rng.random() < 0.4:
                        adj[v] |= (1 << w)
            elif mode == 'dp1':
                u = rng.randrange(v)
                adj[v] |= (1 << u)
                for w in range(v):
                    if rng.random() < 0.4:
                        adj[w] |= (1 << v)
            elif mode == 'sink':
                for w in range(v):
                    if rng.random() < 0.4:
                        adj[w] |= (1 << v)
            else:
                for w in range(v):
                    if rng.random() < 0.4:
                        adj[v] |= (1 << w)
        rem = (1 << n) - 1
        peel_order = []
        while True:
            found_v = -1
            for u in range(n):
                if not ((rem >> u) & 1):
                    continue
                od = (adj[u] & rem).bit_count()
                idg = sum(1 for w in range(n) if ((rem >> w) & 1) and ((adj[w] >> u) & 1))
                if min(od, idg) <= 1:
                    found_v = u
                    peel_order.append((u, od <= 1))
                    rem ^= (1 << u)
                    break
            if found_v == -1:
                break
        assert rem.bit_count() <= 6
        A, B = find_two_kp_partition(n, adj, rem)
        cur = rem
        for u, is_dp1 in reversed(peel_order):
            if is_dp1:
                out_u = adj[u] & cur
                if (out_u & A) == 0:
                    A |= (1 << u)
                else:
                    assert (out_u & B) == 0
                    B |= (1 << u)
            else:
                in_u = sum(1 << w for w in range(n) if ((cur >> w) & 1) and ((adj[w] >> u) & 1))
                if (in_u & A) == 0:
                    A |= (1 << u)
                else:
                    assert (in_u & B) == 0
                    B |= (1 << u)
            cur |= (1 << u)
        assert (A | B) == (1 << n) - 1 and (A & B) == 0
        assert is_okp_mask(n, adj, A) and is_okp_mask(n, adj, B)
        m1_checked += 1

    counts = {'a': 0, 'b': 0, 'c_sink': 0, 'core': 0, 'c_back': 0}
    for trial in range(120):
        n = rng.randint(6, 9)
        k = n - 1
        k1 = rng.randint(1, k - 1)
        k2 = k - k1
        target_case = ['a', 'b', 'c_sink', 'core', 'c_back'][trial % 5]
        while True:
            adj = [0] * n
            if target_case == 'a':
                for i in range(1, n):
                    for j in range(i + 1, n):
                        if rng.random() < 0.45:
                            adj[i] |= (1 << j)
                adj[0] |= (1 << 1)
                for i in range(1, n):
                    if rng.random() < 0.4:
                        adj[0] |= (1 << i)
                    if rng.random() < 0.4:
                        adj[i] |= (1 << 0)
            else:
                a1 = random_okp_adj(k1, rng, 0.5)
                a2 = random_okp_adj(k2, rng, 0.5)
                for i in range(k1):
                    for j in range(k1):
                        if (a1[i] >> j) & 1:
                            adj[1 + i] |= (1 << (1 + j))
                for i in range(k2):
                    for j in range(k2):
                        if (a2[i] >> j) & 1:
                            adj[1 + k1 + i] |= (1 << (1 + k1 + j))
                for i in range(k1):
                    for j in range(k2):
                        if rng.random() < 0.4:
                            adj[1 + i] |= (1 << (1 + k1 + j))
                        if rng.random() < 0.4:
                            adj[1 + k1 + j] |= (1 << (1 + i))
                if target_case in ('b', 'c_sink', 'c_back'):
                    for u in range(1, n):
                        adj[u] &= ~(1 << 1)
                    adj[0] |= (1 << 1)
                    if target_case == 'c_sink':
                        adj[1] = 0
                    elif target_case == 'c_back':
                        adj[1] |= (1 << 0)
                for u in range(1, n):
                    if rng.random() < 0.45:
                        adj[0] |= (1 << u)
                    if target_case != 'b' and rng.random() < 0.45:
                        adj[u] |= (1 << 0)
                if target_case == 'b':
                    adj[1] |= (1 << 0)
            if not is_sf(n, adj):
                continue
            H_mask = ((1 << n) - 1) ^ 1
            H_star = H_mask
            while True:
                removed = False
                for u in range(1, n):
                    if not ((H_star >> u) & 1):
                        continue
                    if not any(((H_star >> w) & 1) and ((adj[w] >> u) & 1) for w in range(1, n)):
                        H_star ^= (1 << u)
                        removed = True
                if not removed:
                    break
            A_mask = H_mask ^ H_star
            if target_case == 'a' and H_star != 0:
                continue
            if target_case != 'a' and H_star == 0:
                continue
            in_0_Hstar = any(((H_star >> w) & 1) and ((adj[w] >> 0) & 1) for w in range(1, n))
            if target_case == 'b' and in_0_Hstar:
                continue
            if target_case in ('c_sink', 'core', 'c_back') and not in_0_Hstar:
                continue
            back_arcs = any(((A_mask >> u) & 1) and ((adj[u] & (H_star | 1)) != 0) for u in range(1, n))
            if target_case == 'core' and A_mask != 0:
                continue
            if target_case == 'c_sink' and (A_mask == 0 or back_arcs):
                continue
            if target_case == 'c_back' and (A_mask == 0 or not back_arcs):
                continue
            break

        counts[target_case] += 1
        if target_case == 'a':
            assert is_okp_mask(n, adj, 1) and is_okp_mask(n, adj, H_mask)
        elif target_case == 'b':
            U_star, T_star = find_two_kp_partition(n, adj, H_star)
            assert is_okp_mask(n, adj, U_star | 1) and is_okp_mask(n, adj, T_star | A_mask)
        elif target_case == 'c_sink':
            rem = (1 << n) - 1
            peeled = 0
            while peeled != A_mask:
                found_sink = -1
                for u in range(1, n):
                    if ((A_mask & ~peeled) >> u) & 1:
                        if (adj[u] & rem) == 0:
                            found_sink = u
                            break
                assert found_sink != -1
                rem ^= (1 << found_sink)
                peeled |= (1 << found_sink)
            assert rem == (H_star | 1)
        t_opt, mu = solve_fsp_exact(n, adj)
        assert t_opt >= Fraction(1, 2)
        verify_fsp_dist(n, adj, mu)

    print(f"[Gate 2 PASS] Audit Lane 249 Thm 3.2 (10/10 VT), M1-Peeling ({m1_checked}/120 constructive Two-KP), & Thm 3.3 ({sum(counts.values())}/120, split={counts}) PASS.")


# ---------------------------------------------------------------------------
# Gate 3: NEW Theorem 2.1 (Exact Non-Semicomplete n=7 Two-KP & Universal n<=7 FSP)
# ---------------------------------------------------------------------------

def has_induced_c3(n, adj, mask):
    verts = [i for i in range(n) if (mask >> i) & 1]
    for a, b, c in combinations(verts, 3):
        ab, ba = (adj[a] >> b) & 1, (adj[b] >> a) & 1
        bc, cb = (adj[b] >> c) & 1, (adj[c] >> b) & 1
        ca, ac = (adj[c] >> a) & 1, (adj[a] >> c) & 1
        if (ab and bc and ca and not (ba or cb or ac)) or (ac and cb and ba and not (ca or bc or ab)):
            return True
    return False

def gate3_new_thm21_n7():
    pairs4 = list(combinations(range(4), 2))
    k4_star_cnt = 0
    for code in range(4 ** 6):
        adj = [0] * 4
        x = code
        for u, v in pairs4:
            s = x & 3
            x >>= 2
            if s & 1:
                adj[u] |= (1 << v)
            if s & 2:
                adj[v] |= (1 << u)
        okp = is_okp_mask(4, adj, 15)
        c3 = has_induced_c3(4, adj, 15)
        if okp != (not c3):
            assert not okp and not c3
            assert is_semicomplete(4, adj), "Non-semicomplete 4v mismatch!"
            k4_star_cnt += 1
    assert k4_star_cnt == 6, f"Expected 6 labeled K4* copies, got {k4_star_cnt}"

    blocking_W = [
        [6, 20, 8, 3, 1],
        [14, 20, 24, 2, 1],
        [6, 20, 24, 3, 1],
        [14, 20, 24, 3, 1],
        [6, 12, 16, 5, 3],
        [24, 5, 17, 6, 3],
        [14, 20, 24, 18, 1],
        [12, 21, 24, 18, 1],
        [14, 21, 24, 18, 1],
        [6, 12, 24, 17, 3],
        [6, 13, 24, 17, 3],
        [20, 13, 24, 17, 3],
        [22, 13, 24, 17, 3],
        [20, 13, 26, 17, 3],
    ]
    auto_cnt = 0
    zero_block_cnt = 0
    n7_star_copies = []
    for wi, W in enumerate(blocking_W):
        for skip in range(5):
            assert not is_okp_mask(5, W, 31 ^ (1 << skip))
        req_pairs = []
        auto_2kp = False
        for a in range(5):
            for b in range(a + 1, 5):
                if is_okp_mask(5, W, 31 ^ (1 << a) ^ (1 << b)):
                    ab, ba = (W[a] >> b) & 1, (W[b] >> a) & 1
                    if ab == ba:
                        auto_2kp = True
                        break
                    req_pairs.append((a, b) if ab else (b, a))
            if auto_2kp:
                break
        if auto_2kp:
            auto_cnt += 1
            continue
        m = len(req_pairs)
        valid_blocks = 0
        for mask in range(1 << m):
            st = [[0] * 5, [0] * 5]
            ok = True
            for i, (a, b) in enumerate(req_pairs):
                who = (mask >> i) & 1
                if st[who][a] == 2 or st[who][b] == 1:
                    ok = False
                    break
                st[who][a] = 1
                st[who][b] = 2
            if not ok:
                continue
            valid_blocks += 1
            free = [(who, x) for who in range(2) for x in range(5) if st[who][x] == 0]
            for vals in product(range(4), repeat=len(free)):
                adj7 = list(W) + [0, 0]
                for who in range(2):
                    vtx = 5 + who
                    for x in range(5):
                        if st[who][x] == 1:
                            adj7[vtx] |= (1 << x)
                        elif st[who][x] == 2:
                            adj7[x] |= (1 << vtx)
                for (who, x), val in zip(free, vals):
                    vtx = 5 + who
                    if val & 1:
                        adj7[vtx] |= (1 << x)
                    if val & 2:
                        adj7[x] |= (1 << vtx)
                if find_two_kp_partition(7, adj7) is None:
                    n7_star_copies.append(adj7)
        if valid_blocks == 0:
            zero_block_cnt += 1
    assert auto_cnt == 11 and zero_block_cnt == 2 and len(n7_star_copies) == 6

    n7s = [14, 52, 88, 82, 97, 13, 3]
    assert n7s in n7_star_copies
    assert is_sf(7, n7s) and not is_semicomplete(7, n7s) and find_two_kp_partition(7, n7s) is None
    for q1, q2 in [(1, 16), (96, 16)]:
        verify_fsp_dist(7, n7s, {q1: Fraction(1, 2), q2: Fraction(1, 2)})
    t_n7s, _ = solve_fsp_exact(7, n7s)
    assert t_n7s == Fraction(5, 8)

    rng = random.Random(2513)
    for trial in range(150):
        n = rng.choice([3, 4, 5, 6, 7, 7, 7])
        while True:
            adj = [0] * n
            p = rng.uniform(0.25, 0.7)
            for i in range(n):
                for j in range(n):
                    if i != j and rng.random() < p:
                        adj[i] |= (1 << j)
            if is_sf(n, adj):
                break
        t_opt, mu = solve_fsp_exact(n, adj)
        assert t_opt >= Fraction(1, 2)
        verify_fsp_dist(n, adj, mu)

    print(f"[Gate 3 PASS] NEW Thm 2.1: 4096/4096 4v OKP (6 K4* all semi), 14/14 5v cores (11 auto, 2 zero-block, 6 copies of unique N7* w/ Strong-P & t=5/8), & 150/150 n<=7 SF FSP PASS.")


# ---------------------------------------------------------------------------
# Gate 4: NEW Theorems 2.2, 2.3 & 2.4 ({v} u Two-KP & n=8 SF FSP)
# ---------------------------------------------------------------------------

def gate4_new_thms_v_twokp_and_n8():
    rng = random.Random(2514)
    thm22_closed = 0
    thm22_kernel = 0
    thm22_caseA = 0
    thm22_R_non_sf = 0
    for trial in range(200):
        n = rng.choice([7, 8, 9])
        k = n - 1
        k1 = rng.randint(1, k - 1)
        k2 = k - k1
        req_sf_H = (trial % 2 == 0)
        while True:
            adj = [0] * n
            a1 = random_okp_adj(k1, rng, rng.uniform(0.3, 0.7))
            a2 = random_okp_adj(k2, rng, rng.uniform(0.3, 0.7))
            for i in range(k1):
                for j in range(k1):
                    if (a1[i] >> j) & 1:
                        adj[1 + i] |= (1 << (1 + j))
            for i in range(k2):
                for j in range(k2):
                    if (a2[i] >> j) & 1:
                        adj[1 + k1 + i] |= (1 << (1 + k1 + j))
            for i in range(k1):
                for j in range(k2):
                    if rng.random() < 0.4:
                        adj[1 + i] |= (1 << (1 + k1 + j))
                    if rng.random() < 0.4:
                        adj[1 + k1 + j] |= (1 << (1 + i))
            if req_sf_H:
                if not all(any((adj[u] >> v) & 1 for u in range(1, n)) for v in range(1, n)):
                    continue
            for u in range(1, n):
                if rng.random() < 0.35:
                    adj[0] |= (1 << u)
                if rng.random() < 0.35:
                    adj[u] |= (1 << 0)
            if is_sf(n, adj):
                break
        full = (1 << n) - 1
        R_mask = full ^ (1 | adj[0])
        in_0 = sum(1 << u for u in range(1, n) if (adj[u] >> 0) & 1)
        if R_mask == 0:
            thm22_kernel += 1
            verify_fsp_dist(n, adj, {1: Fraction(1)})
        elif adj[0] != 0:
            R_sf = all(
                any(((R_mask >> w) & 1) and ((adj[w] >> u) & 1) for w in range(1, n))
                for u in range(1, n) if (R_mask >> u) & 1
            )
            if R_sf:
                S1, S2 = find_strong_p_pair(n, adj, R_mask)
                S1_tilde = S1 if (S1 & in_0) else (S1 | 1)
                S2_tilde = S2 if (S2 & in_0) else (S2 | 1)
                assert cov2_mask(n, adj, S1_tilde) == full and ((cov1_mask(n, adj, S1_tilde) >> 0) & 1)
                assert cov2_mask(n, adj, S2_tilde) == full and ((cov1_mask(n, adj, S2_tilde) >> 0) & 1)
                if (S1 & in_0) == 0 or (S2 & in_0) == 0:
                    thm22_closed += 1
                    verify_fsp_dist(n, adj, {S1_tilde: Fraction(1, 2), S2_tilde: Fraction(1, 2)})
                else:
                    thm22_caseA += 1
            else:
                thm22_R_non_sf += 1
        t_opt, mu = solve_fsp_exact(n, adj)
        assert t_opt >= Fraction(1, 2)
        verify_fsp_dist(n, adj, mu)

    p7 = make_p7()
    Q1, Q2, S1, S2 = 1 << 1, 1 << 4, 1 << 3, 1 << 5
    for _ in range(100):
        w = [Fraction(rng.randint(0, 10), rng.randint(1, 4)) for _ in range(7)]
        lam = Fraction(rng.randint(0, 10), rng.randint(1, 4))
        phi_star = Fraction(1, 2) * (sum(w) - lam * 7)
        def phi(q):
            c = cov1_mask(7, p7, q)
            return sum(w[i] for i in range(7) if (c >> i) & 1) - lam * q.bit_count()
        lhs4 = phi(Q1) + phi(Q2) + phi(S1) + phi(S2)
        w_out0 = sum(w[i] for i in range(7) if (p7[0] >> i) & 1)
        assert lhs4 >= 4 * phi_star + lam * (3 + 2) - w_out0
        if w[0] <= lam:
            assert max(phi(Q1), phi(Q2)) >= phi_star
        if w_out0 <= 5 * lam:
            assert max(phi(Q1), phi(Q2), phi(S1), phi(S2)) >= phi_star

    n7s = [14, 52, 88, 82, 97, 13, 3]
    for trial in range(150):
        if trial < 50:
            base = list(p7) + [0]
            for u in range(7):
                if rng.random() < 0.4:
                    base[7] |= (1 << u)
                if rng.random() < 0.4:
                    base[u] |= (1 << 7)
            if not is_sf(8, base):
                base[0] |= (1 << 7)
            adj = base
        elif trial < 100:
            base = list(n7s) + [0]
            for u in range(7):
                if rng.random() < 0.4:
                    base[7] |= (1 << u)
                if rng.random() < 0.4:
                    base[u] |= (1 << 7)
            if not is_sf(8, base):
                base[0] |= (1 << 7)
            adj = base
        else:
            while True:
                adj = [0] * 8
                for i in range(8):
                    for j in range(8):
                        if i != j and rng.random() < 0.38:
                            adj[i] |= (1 << j)
                if is_sf(8, adj):
                    break
        t_opt, mu = solve_fsp_exact(8, adj)
        assert t_opt >= Fraction(1, 2)
        verify_fsp_dist(8, adj, mu)

    print(f"[Gate 4 PASS] NEW Thms 2.2-2.4: 200/200 {{v}}uTwo-KP FSP (Thm 2.2 Strong-P={thm22_closed}, kern={thm22_kernel}, CaseA={thm22_caseA}, R-nonSF={thm22_R_non_sf}), 100/100 4-QK dual, & 150/150 n=8 SF FSP PASS.")


# ---------------------------------------------------------------------------
# Gate 5: NEW Theorems 3.A & 3.A' (Degree-1 FSP Lifts & Obstructions)
# ---------------------------------------------------------------------------

def gate5_new_degree1_fsp_lifts():
    rng = random.Random(2515)
    p7 = make_p7()
    n7s = [14, 52, 88, 82, 97, 13, 3]
    bases = [(7, p7), (7, n7s)]
    for _ in range(38):
        n = rng.choice([5, 6, 7])
        while True:
            adj = [0] * n
            for i in range(n):
                for j in range(n):
                    if i != j and rng.random() < 0.35:
                        adj[i] |= (1 << j)
            if is_sf(n, adj):
                bases.append((n, adj))
                break

    dig_lifts = 0
    dig_branches = [0, 0]
    for n, base in bases:
        _, mu = solve_fsp_exact(n, base)
        for _ in range(3):
            u = rng.randrange(n)
            adj = list(base) + [1 << u]
            adj[u] |= (1 << n)
            for w in range(n):
                if w != u and rng.random() < 0.35:
                    adj[w] |= (1 << n)
            in_v = sum(1 << w for w in range(n) if (adj[w] >> n) & 1)
            tA, tB, tC = [], [], []
            pA = pB = pC = Fraction(0)
            for q, prob in mu.items():
                c1 = cov1_mask(n, base, q)
                if q & in_v:
                    tA.append((q, prob)); pA += prob
                elif c1 & in_v:
                    tB.append((q, prob)); pB += prob
                else:
                    tC.append((q, prob)); pC += prob
            assert pC <= Fraction(1, 2)
            new_mu = {}
            def add_w(q, wt):
                if wt > 0:
                    new_mu[q] = new_mu.get(q, Fraction(0)) + wt
            for q, prob in tA:
                add_w(q, prob)
            for q, prob in tC:
                add_w(q | (1 << n), prob)
            if pA + pC >= Fraction(1, 2):
                dig_branches[0] += 1
                for q, prob in tB:
                    add_w(q, prob)
            else:
                dig_branches[1] += 1
                alpha = (Fraction(1, 2) - (pA + pC)) / pB
                assert Fraction(0) < alpha < Fraction(1)
                for q, prob in tB:
                    add_w(q, (1 - alpha) * prob)
                    add_w(q | (1 << n), alpha * prob)
            verify_fsp_dist(n + 1, adj, new_mu)
            dig_lifts += 1

    ori_lifts = 0
    while ori_lifts < 100:
        n, base = rng.choice(bases)
        _, mu = solve_fsp_exact(n, base)
        u = rng.randrange(n)
        out_u = [w for w in range(n) if (base[u] >> w) & 1]
        if not out_u:
            continue
        w0 = rng.choice(out_u)
        adj = list(base) + [1 << u]
        adj[w0] |= (1 << n)
        for w in range(n):
            if w != u and w != w0 and rng.random() < 0.3:
                adj[w] |= (1 << n)
        in_v = sum(1 << w for w in range(n) if (adj[w] >> n) & 1)
        tA, tB1, tB2, tC = [], [], [], []
        pA = pB1 = pB2 = pC = Fraction(0)
        for q, prob in mu.items():
            c1 = cov1_mask(n, base, q)
            if q & in_v:
                tA.append((q, prob)); pA += prob
            elif c1 & in_v:
                if (q >> u) & 1:
                    tB1.append((q, prob)); pB1 += prob
                else:
                    tB2.append((q, prob)); pB2 += prob
            else:
                assert ((q >> u) & 1) == 0
                tC.append((q, prob)); pC += prob
        if pB1 > Fraction(1, 2):
            continue
        assert pC <= Fraction(1, 2)
        new_mu = {}
        def add_w2(q, wt):
            if wt > 0:
                new_mu[q] = new_mu.get(q, Fraction(0)) + wt
        for q, prob in tA:
            add_w2(q, prob)
        for q, prob in tB1:
            add_w2(q, prob)
        for q, prob in tC:
            add_w2(q | (1 << n), prob)
        if pA + pC >= Fraction(1, 2):
            for q, prob in tB2:
                add_w2(q, prob)
        else:
            alpha = (Fraction(1, 2) - (pA + pC)) / pB2
            assert Fraction(0) < alpha <= Fraction(1)
            for q, prob in tB2:
                add_w2(q, (1 - alpha) * prob)
                add_w2(q | (1 << n), alpha * prob)
        verify_fsp_dist(n + 1, adj, new_mu)
        ori_lifts += 1

    c4 = [1 << 1, 1 << 2, 1 << 3, 1 << 0]
    q_base = (1 << 0) | (1 << 2)
    verify_fsp_dist(4, c4, {q_base: Fraction(1)})
    for label, g5 in [
        ("ori_dp1", [2, 4 | 16, 8, 1, 1]),
        ("ori_dm1", [2, 4 | 16, 8, 1, 4]),
        ("dig_dm1", [2, 4 | 16, 8, 1, 2 | 4]),
    ]:
        assert ((cov1_mask(5, g5, q_base) >> 4) & 1) == 0
        assert (g5[4] & q_base) != 0
        t_opt, mu5 = solve_fsp_exact(5, g5)
        assert t_opt == Fraction(1)
        verify_fsp_dist(5, g5, mu5)

    print(f"[Gate 5 PASS] NEW Thms 3.A ({dig_lifts}/120 exact digon d^+=1 lifts, branches={dig_branches}) & 3.A' ({ori_lifts}/100 ori d^+=1 3-cycle lifts) + 3/3 C4 black-box obstructions PASS.")


# ---------------------------------------------------------------------------
# Gate 6: NEW Theorem 3.B (FSP/WLQK/SQK Hierarchy, Sink-Attachment Duality, & Substitution)
# ---------------------------------------------------------------------------

def gate6_hierarchy_and_duality():
    rng = random.Random(2516)
    p7 = make_p7()
    sink_checks = 0
    for trial in range(100):
        if trial < 30:
            n, adj = 7, p7
        else:
            n = rng.choice([4, 5, 6])
            while True:
                adj = [0] * n
                for i in range(n):
                    for j in range(n):
                        if i != j and rng.random() < 0.4:
                            adj[i] |= (1 << j)
                if is_sf(n, adj):
                    break
        w = [rng.randint(0, 3) for _ in range(n)]
        qks = all_qks(n, adj)
        min_ext = min(
            q.bit_count() + sum(w[v] for v in range(n) if not ((cov1_mask(n, adj, q) >> v) & 1))
            for q in qks
        )
        sqk_holds = (2 * min_ext <= n + sum(w))
        dual_holds = any(
            2 * (sum(w[v] for v in range(n) if (cov1_mask(n, adj, q) >> v) & 1) - q.bit_count()) >= sum(w) - n
            for q in qks
        )
        assert sqk_holds == dual_holds and sqk_holds is True
        sink_checks += 1

    w4 = [1 << 2, 0, 1 << 1, 1 << 2]
    assert not is_sf(4, w4)
    qks4 = all_qks(4, w4)
    assert any(2 * q.bit_count() <= 4 for q in qks4)
    t_wlqk, _ = solve_fsp_exact(4, w4, qks=qks4, size_cap=Fraction(4))
    t_fsp, _ = solve_fsp_exact(4, w4, qks=qks4)
    assert t_wlqk == Fraction(1) and t_fsp == Fraction(0)

    sub_lifts = 0
    for trial in range(50):
        n = rng.choice([4, 5, 7])
        if n == 7:
            D = p7
        else:
            while True:
                D = [0] * n
                for i in range(n):
                    for j in range(n):
                        if i != j and rng.random() < 0.45:
                            D[i] |= (1 << j)
                if is_sf(n, D):
                    break
        _, muD = solve_fsp_exact(n, D)
        m = rng.choice([2, 3, 4])
        if m == 2:
            H, K = [2, 1], 1
        elif m == 3:
            H, K = [6, 4, 0], 1
        else:
            H, K = [2, 4, 8, 1], 5
        N = n - 1 + m
        big = [0] * N
        for i in range(m):
            for j in range(m):
                if (H[i] >> j) & 1:
                    big[i] |= (1 << j)
        for u in range(1, n):
            for v in range(1, n):
                if (D[u] >> v) & 1:
                    big[m + u - 1] |= (1 << (m + v - 1))
            if (D[0] >> u) & 1:
                for i in range(m):
                    big[i] |= (1 << (m + u - 1))
            if (D[u] >> 0) & 1:
                for i in range(m):
                    big[m + u - 1] |= (1 << i)
        big_mu = {}
        for q, prob in muD.items():
            q_rest = 0
            for u in range(1, n):
                if (q >> u) & 1:
                    q_rest |= (1 << (m + u - 1))
            q_new = (q_rest | K) if (q & 1) else q_rest
            big_mu[q_new] = big_mu.get(q_new, Fraction(0)) + prob
        verify_fsp_dist(N, big, big_mu)
        sub_lifts += 1

    print(f"[Gate 6 PASS] NEW Thm 3.B: {sink_checks}/100 weighted sink-attachment dual checks, W4_sep (SQK+WLQK vs FSP), & {sub_lifts}/50 kernel modular substitution FSP lifts PASS.")


if __name__ == "__main__":
    gate1_audit_thm31()
    gate2_audit_thm32_m1_thm33()
    gate3_new_thm21_n7()
    gate4_new_thms_v_twokp_and_n8()
    gate5_new_degree1_fsp_lifts()
    gate6_hierarchy_and_duality()
    print("ALL 6 GATES PASSED (exit 0).")
