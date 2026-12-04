#!/usr/bin/env python3
"""Exact independent integer verifier for scratch/sqk-lane-ch1-pivot-5col."""

import random
from collections import deque


def from_masks(out_masks):
    n = len(out_masks)
    out = list(out_masks)
    inn = [0] * n
    undir = [0] * n
    for u in range(n):
        assert (out[u] >> u) & 1 == 0, f"Loop at {u}"
        for v in range(n):
            if (out[u] >> v) & 1:
                inn[v] |= (1 << u)
                undir[u] |= (1 << v)
                undir[v] |= (1 << u)
    return n, out, inn, undir


def from_arcs(n, arcs):
    out = [0] * n
    for u, v in arcs:
        assert u != v
        out[u] |= (1 << v)
    return from_masks(out)


def is_source_free(n, inn):
    return all(inn[i] != 0 for i in range(n))


def is_oriented(n, out, inn):
    return all((out[i] & inn[i]) == 0 for i in range(n))


def is_sc(n, out, inn):
    all_m = (1 << n) - 1
    for adj in (out, inn):
        vis = 1
        q = 1
        while q:
            u = (q & -q).bit_length() - 1
            q &= q - 1
            nxt = adj[u] & ~vis
            vis |= nxt
            q |= nxt
        if vis != all_m:
            return False
    return True


def is_qk(n, out, q_mask):
    all_m = (1 << n) - 1
    cov = 0
    t = q_mask
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        if out[u] & q_mask:
            return False
        cov |= (1 << u) | out[u]
        o = out[u]
        while o:
            v = (o & -o).bit_length() - 1
            o &= o - 1
            cov |= out[v]
    return cov == all_m


def nplus_closed(out, mask):
    res = mask
    t = mask
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        res |= out[u]
    return res


def enumerate_qks(n, out, undir, sub=None):
    if sub is None:
        sub = (1 << n) - 1
    r2 = [0] * n
    adj = [0] * n
    for i in range(n):
        if not ((sub >> i) & 1):
            continue
        r = ((1 << i) | out[i]) & sub
        o = out[i] & sub
        while o:
            j = (o & -o).bit_length() - 1
            o &= o - 1
            r |= out[j] & sub
        r2[i] = r
        adj[i] = ((1 << i) | undir[i]) & sub
    qks = []

    def dfs(v, cur, cov, avail):
        if cov == sub:
            qks.append(cur)
        if v >= n:
            return
        rem = avail & ~((1 << v) - 1)
        if cov != sub:
            mc = cov
            t = rem
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                mc |= r2[u]
            if mc != sub:
                return
        if not rem:
            return
        u = (rem & -rem).bit_length() - 1
        dfs(u + 1, cur | (1 << u), cov | r2[u], avail & ~adj[u])
        dfs(u + 1, cur, cov, avail & ~(1 << u))

    dfs(0, 0, 0, sub)
    return qks


def find_out_kernel(n, out, undir, sub):
    if sub == 0:
        return 0
    ans = [None]

    def dfs(cur, cov, avail):
        if ans[0] is not None:
            return
        if cov == sub:
            ans[0] = cur
            return
        if not avail:
            return
        mc = cov
        t = avail
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            mc |= ((1 << u) | out[u]) & sub
        if mc != sub:
            return
        u = (avail & -avail).bit_length() - 1
        dfs(cur | (1 << u), cov | (((1 << u) | out[u]) & sub), avail & ~((1 << u) | undir[u]))
        if ans[0] is None:
            dfs(cur, cov, avail & ~(1 << u))

    dfs(0, 0, sub)
    return ans[0]


def is_bipartite(n, undir, sub):
    c = [-1] * n
    for i in range(n):
        if not ((sub >> i) & 1) or c[i] != -1:
            continue
        c[i] = 0
        dq = deque([i])
        while dq:
            u = dq.popleft()
            nb = undir[u] & sub
            while nb:
                v = (nb & -nb).bit_length() - 1
                nb &= nb - 1
                if c[v] == -1:
                    c[v] = 1 - c[u]
                    dq.append(v)
                elif c[v] == c[u]:
                    return False
    return True


def eval_ch1_max_def(n, undir, q_mask):
    max_def = -10**9
    rem = q_mask
    clusters = []
    while rem:
        s = (rem & -rem).bit_length() - 1
        comp = 1 << s
        front = comp
        rem &= ~comp
        while front:
            b1 = 0
            t = front
            while t:
                u = (t & -t).bit_length() - 1
                t &= t - 1
                b1 |= undir[u]
            nxt = 0
            r = rem
            while r:
                v = (r & -r).bit_length() - 1
                r &= r - 1
                if undir[v] & b1:
                    nxt |= 1 << v
            comp |= nxt
            rem &= ~nxt
            front = nxt
        b1 = 0
        t = comp
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            b1 |= undir[u]
        b1 &= ~comp
        clusters.append((comp, b1))
        d = comp.bit_count() - b1.bit_count()
        if d > max_def:
            max_def = d
    return max_def, clusters


def eval_hd3_def(n, undir, q_mask):
    all_m = (1 << n) - 1
    vmq = all_m & ~q_mask
    nb = [0] * n
    tq = q_mask
    while tq:
        i = (tq & -tq).bit_length() - 1
        tq &= tq - 1
        d1 = undir[i]
        d2 = d1
        t = d1
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            d2 |= undir[j]
        d3 = d2
        t = d2
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            d3 |= undir[j]
        nb[i] = d3 & vmq
    mr = [-1] * n

    def aug(u, vis):
        cand = nb[u] & ~vis[0]
        while cand:
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            vis[0] |= 1 << v
            if mr[v] == -1 or aug(mr[v], vis):
                mr[v] = u
                return True
        return False

    m = 0
    tq = q_mask
    while tq:
        u = (tq & -tq).bit_length() - 1
        tq &= tq - 1
        if aug(u, [0]):
            m += 1
    return q_mask.bit_count() - m


def check_twin_ch1(n_base, base_arcs, t1_in, t1_out, m1, t2_in, t2_out, m2):
    """Exact twin-compressed min_{Q in Q(D)} max_def_{C_H1}(Q)."""
    out = [0] * n_base
    inn = [0] * n_base
    undir = [0] * n_base
    for u, v in base_arcs:
        out[u] |= 1 << v
        inn[v] |= 1 << u
        undir[u] |= 1 << v
        undir[v] |= 1 << u
    r2_base = [0] * n_base
    r2_reaches_t1 = [False] * n_base
    r2_reaches_t2 = [False] * n_base
    for u in range(n_base):
        r = (1 << u) | out[u]
        for v in range(n_base):
            if (out[u] >> v) & 1:
                r |= out[v]
                if (t1_in >> v) & 1:
                    r2_reaches_t1[u] = True
                if (t2_in >> v) & 1:
                    r2_reaches_t2[u] = True
        if (t1_in >> u) & 1:
            r2_reaches_t1[u] = True
            r |= t1_out
        if (t2_in >> u) & 1:
            r2_reaches_t2[u] = True
            r |= t2_out
        r2_base[u] = r
    r2_t1_base = t1_out
    for v in range(n_base):
        if (t1_out >> v) & 1:
            r2_t1_base |= out[v]
    r2_t1_reaches_t2 = bool(t1_out & t2_in)
    r2_t2_base = t2_out
    for v in range(n_base):
        if (t2_out >> v) & 1:
            r2_t2_base |= out[v]
    r2_t2_reaches_t1 = bool(t2_out & t1_in)

    all_base = (1 << n_base) - 1
    t1_undir = t1_in | t1_out
    t2_undir = t2_in | t2_out
    best_def = 10**9
    for qb in range(1 << n_base):
        if any(((qb >> u) & 1) and (out[u] & qb) for u in range(n_base)):
            continue
        t1_can = (qb & t1_undir) == 0
        t2_can = (qb & t2_undir) == 0
        cov_b = 0
        cov_t1 = False
        cov_t2 = False
        for u in range(n_base):
            if (qb >> u) & 1:
                cov_b |= r2_base[u]
                cov_t1 = cov_t1 or r2_reaches_t1[u]
                cov_t2 = cov_t2 or r2_reaches_t2[u]
        cands1 = [0] + ([1, m1] if t1_can else [])
        cands2 = [0] + ([1, m2] if t2_can else [])
        for k1 in cands1:
            for k2 in cands2:
                cb = cov_b | (r2_t1_base if k1 > 0 else 0) | (r2_t2_base if k2 > 0 else 0)
                if cb != all_base:
                    continue
                ct1 = cov_t1 or (k2 > 0 and r2_t2_reaches_t1)
                ct2 = cov_t2 or (k1 > 0 and r2_t1_reaches_t2)
                if not ct1 and k1 != m1:
                    continue
                if not ct2 and k2 != m2:
                    continue
                nodes = []
                for u in range(n_base):
                    if (qb >> u) & 1:
                        nodes.append((1, undir[u], m1 if ((t1_undir >> u) & 1) else 0, m2 if ((t2_undir >> u) & 1) else 0))
                if k1 > 0:
                    nodes.append((k1, t1_undir, 0, 0))
                if k2 > 0:
                    nodes.append((k2, t2_undir, 0, 0))
                m_nodes = len(nodes)
                vis = [False] * m_nodes
                max_def = -10**9
                for i in range(m_nodes):
                    if vis[i]:
                        continue
                    comp = [i]
                    vis[i] = True
                    idx = 0
                    while idx < len(comp):
                        cur = comp[idx]
                        idx += 1
                        _, bm, c1, c2 = nodes[cur]
                        for j in range(m_nodes):
                            if vis[j]:
                                continue
                            _, jbm, jc1, jc2 = nodes[j]
                            if (bm & jbm) or (c1 and jc1) or (c2 and jc2):
                                vis[j] = True
                                comp.append(j)
                    szA = sum(nodes[x][0] for x in comp)
                    b_mask = 0
                    ht1 = 0
                    ht2 = 0
                    for x in comp:
                        b_mask |= nodes[x][1]
                        ht1 = max(ht1, nodes[x][2])
                        ht2 = max(ht2, nodes[x][3])
                    szB = b_mask.bit_count() + ht1 + ht2
                    if szA - szB > max_def:
                        max_def = szA - szB
                if max_def < best_def:
                    best_def = max_def
    return best_def


def build_ch1_any_ce(a_sz, m1, m2):
    n = 3 + a_sz + m1 + m2
    arcs = [(0, 1), (1, 2), (2, 0)]
    for i in range(a_sz):
        a = 3 + i
        arcs += [(0, a), (a, 1), (a, 2)]
    off1 = 3 + a_sz
    off2 = off1 + m1
    for i in range(m1):
        arcs.append((1, off1 + i))
    for i in range(m2):
        arcs.append((2, off2 + i))
    return from_arcs(n, arcs)


def build_sc_abr(a_sz, m1, m2):
    x, y, z, br = 3 + a_sz, 4 + a_sz, 5 + a_sz, 6 + a_sz
    off1 = br + 1
    off2 = off1 + m1
    n = off2 + m2
    arcs = [(0, 1), (1, 2), (2, 0)]
    for i in range(a_sz):
        a = 3 + i
        arcs += [(0, a), (a, 1), (a, 2), (a, br)]
    arcs += [(x, y), (y, z), (z, x), (z, br), (br, 0), (1, br), (2, br)]
    for i in range(m1):
        arcs += [(1, off1 + i), (off1 + i, x)]
    for i in range(m2):
        arcs += [(2, off2 + i), (off2 + i, x)]
    return from_arcs(n, arcs)


def find_any_qk_cl(n, out, inn, sub):
    if sub == 0:
        return 0
    v = (sub & -sub).bit_length() - 1
    rem = sub & ~((1 << v) | out[v])
    q_rem = find_any_qk_cl(n, out, inn, rem)
    if inn[v] & q_rem:
        return q_rem
    return q_rem | (1 << v)


def thm23_cover_qk(n, out, inn, undir, A):
    """Constructive 5-line Universal Out-Kernel-Perfect 1-Cover QK (Theorem 2.3)."""
    all_m = (1 << n) - 1
    W = all_m & ~nplus_closed(out, A)
    QW = find_any_qk_cl(n, out, inn, W)
    outQW = nplus_closed(out, QW) & ~QW
    A_rem = A & ~outQW
    Kp = find_out_kernel(n, out, undir, A_rem)
    assert Kp is not None, "D[A'] must have an out-kernel"
    Q = QW | Kp
    assert is_qk(n, out, Q), "Constructed Q is not a QK"
    assert (nplus_closed(out, Q) & A) == A, "A not 1-dominated by Q"
    return Q


def suite1_kernel_pivot_exclusion():
    # Cross-check Theorem 1.1 on 150 random source-free digraphs (n=7,8, oriented & digons)
    rng = random.Random(42)
    for allow_digons in (False, True):
        for n in (7, 8):
            for _ in range(40):
                arcs = [(i, (i + 1) % n) for i in range(n)]
                for i in range(n):
                    for j in range(n):
                        if i != j and rng.random() < 0.2:
                            if not allow_digons and (j, i) in arcs:
                                continue
                            arcs.append((i, j))
                _, out, inn, undir = from_arcs(n, list(set(arcs)))
                assert is_source_free(n, inn)
                qks = enumerate_qks(n, out, undir)
                min_sz = min(q.bit_count() for q in qks)
                for q in qks:
                    if q.bit_count() != min_sz:
                        continue
                    _, clusters = eval_ch1_max_def(n, undir, q)
                    for A, B1 in clusters:
                        if B1.bit_count() < A.bit_count():
                            assert find_out_kernel(n, out, undir, B1) is None
                            assert B1.bit_count() >= 3 and A.bit_count() >= 4
    # Also verify on CH1_ANY_CE(4, 12, 6): Q* = A = {3,4,5,6}, B1(A) = {0,1,2} = C3 has no out-kernel
    n, out, inn, undir = build_ch1_any_ce(4, 12, 6)
    A = sum(1 << a for a in range(3, 7))
    assert is_qk(n, out, A)
    B1 = 0b111
    assert find_out_kernel(n, out, undir, B1) is None
    print("[PASS] Suite 1: Theorem 1.1 (Kernel-Pivot Exclusion for min QKs) verified.")


def suite2_ch1_any_refutation_and_hd3():
    # 1. Cross-validate twin-compressed evaluator against brute-force QK enumeration on small instances
    n_s, out_s, inn_s, undir_s = build_ch1_any_ce(3, 2, 2)
    qks_s = enumerate_qks(n_s, out_s, undir_s)
    bf_def = min(eval_ch1_max_def(n_s, undir_s, q)[0] for q in qks_s)
    base_arcs = [(0, 1), (1, 2), (2, 0)] + [(0, a) for a in range(3, 6)] + [(a, 1) for a in range(3, 6)] + [(a, 2) for a in range(3, 6)]
    tc_def = check_twin_ch1(6, base_arcs, 1 << 1, 0, 2, 1 << 2, 0, 2)
    assert bf_def == tc_def, f"Mismatch bf={bf_def} vs tc={tc_def}"

    n_sc_s, out_sc_s, inn_sc_s, undir_sc_s = build_sc_abr(3, 2, 2)
    assert is_sc(n_sc_s, out_sc_s, inn_sc_s)
    qks_sc_s = enumerate_qks(n_sc_s, out_sc_s, undir_sc_s)
    bf_sc_def = min(eval_ch1_max_def(n_sc_s, undir_sc_s, q)[0] for q in qks_sc_s)
    x, y, z, br = 6, 7, 8, 9
    sc_base = [(0, 1), (1, 2), (2, 0)]
    for a in range(3, 6):
        sc_base += [(0, a), (a, 1), (a, 2), (a, br)]
    sc_base += [(x, y), (y, z), (z, x), (z, br), (br, 0), (1, br), (2, br)]
    tc_sc_def = check_twin_ch1(10, sc_base, 1 << 1, 1 << x, 2, 1 << 2, 1 << x, 2)
    assert bf_sc_def == tc_sc_def, f"SC Mismatch bf={bf_sc_def} vs tc={tc_sc_def}"

    # 2. Verify Theorem 1.2: CH1_ANY_CE(4, 12, 6) (n=25, def>=1) & CH1_ANY_CE(5, 16, 8) (n=32, def>=2)
    for d, a_sz, m1, m2 in [(1, 4, 12, 6), (2, 5, 16, 8)]:
        n, out, inn, undir = build_ch1_any_ce(a_sz, m1, m2)
        assert is_source_free(n, inn) and is_oriented(n, out, inn)
        b_arcs = [(0, 1), (1, 2), (2, 0)]
        for a in range(3, 3 + a_sz):
            b_arcs += [(0, a), (a, 1), (a, 2)]
        md = check_twin_ch1(3 + a_sz, b_arcs, 1 << 1, 0, m1, 1 << 2, 0, m2)
        assert md == d, f"Expected def={d}, got {md}"
        # Verify Hd3_any still holds on Q = A
        qA = sum(1 << a for a in range(3, 3 + a_sz))
        assert is_qk(n, out, qA) and eval_hd3_def(n, undir, qA) == 0

    # 3. Verify Theorem 1.3: SC_Abr(6, 20, 10) (n=43, SC oriented, def>=1) & SC_Abr(7, 24, 12) (n=50, def>=2)
    for d, a_sz, m1, m2 in [(1, 6, 20, 10), (2, 7, 24, 12)]:
        n, out, inn, undir = build_sc_abr(a_sz, m1, m2)
        assert is_source_free(n, inn) and is_oriented(n, out, inn) and is_sc(n, out, inn)
        x, y, z, br = 3 + a_sz, 4 + a_sz, 5 + a_sz, 6 + a_sz
        b_arcs = [(0, 1), (1, 2), (2, 0)]
        for a in range(3, 3 + a_sz):
            b_arcs += [(0, a), (a, 1), (a, 2), (a, br)]
        b_arcs += [(x, y), (y, z), (z, x), (z, br), (br, 0), (1, br), (2, br)]
        md = check_twin_ch1(7 + a_sz, b_arcs, 1 << 1, 1 << x, m1, 1 << 2, 1 << x, m2)
        assert md == d, f"Expected SC def={d}, got {md}"
        # Verify Hd3_any still holds on Q = A U {y}
        qAy = sum(1 << a for a in range(3, 3 + a_sz)) | (1 << y)
        assert is_qk(n, out, qAy) and eval_hd3_def(n, undir, qAy) == 0

    print("[PASS] Suite 2: Theorems 1.2 & 1.3 (Oriented n=25 & SC Oriented n=43 C_H1_any refutations + Hd3_any survival) verified.")


def suite3_thm23_and_thm21():
    rng = random.Random(2026)
    # 1. Verify Theorem 2.3 (Universal Out-Kernel-Perfect 1-Cover QK) on 200 random 4-col & 5-col digraphs (incl. digons & sources)
    for k_col in (4, 5):
        for allow_digons in (False, True):
            for _ in range(50):
                n = 12
                col = [i % k_col for i in range(n)]
                arcs = []
                for i in range(n):
                    for j in range(n):
                        if col[i] == col[j]:
                            continue
                        if not allow_digons and (j, i) in arcs:
                            continue
                        if rng.random() < 0.35:
                            arcs.append((i, j))
                _, out, inn, undir = from_arcs(n, arcs)
                A = sum(1 << i for i in range(n) if col[i] <= 1)  # bipartite C0 U C1
                Q1 = thm23_cover_qk(n, out, inn, undir, A)
                rem = ((1 << n) - 1) & ~nplus_closed(out, Q1)
                if k_col == 4:
                    assert is_bipartite(n, undir, rem), "4-col remainder must be bipartite"
                    K = find_out_kernel(n, out, undir, rem)
                    assert K is not None
                    outK = nplus_closed(out, K) & ~K
                    Q2 = K | (Q1 & ~outK)
                    assert is_qk(n, out, Q2)
                    assert (nplus_closed(out, Q1) | nplus_closed(out, Q2)) == (1 << n) - 1, "Pair-Split failed"

    # 2. Verify Theorem 2.3 on C4-containing A in general digraphs (n=10, digons allowed)
    for _ in range(50):
        n = 10
        arcs = [(0, 1), (1, 2), (2, 3), (3, 0)]
        for i in range(n):
            for j in range(n):
                if i != j and not (i < 4 and j < 4) and rng.random() < 0.35:
                    arcs.append((i, j))
        _, out, inn, undir = from_arcs(n, arcs)
        thm23_cover_qk(n, out, inn, undir, 0b1111)

    # 3. Verify Theorem 2.1 (Complete k-partite k<=6 Bipartite Remainder & Pair-Split, incl. digons & sources)
    for k in (5, 6):
        for allow_digons in (False, True):
            for _ in range(40):
                m = 3
                n = k * m
                col = [i // m for i in range(n)]
                arcs = []
                for i in range(n):
                    for j in range(i + 1, n):
                        if col[i] == col[j]:
                            continue
                        r = rng.random()
                        if allow_digons and r < 0.15:
                            arcs += [(i, j), (j, i)]
                        elif r < 0.55:
                            arcs.append((i, j))
                        else:
                            arcs.append((j, i))
                _, out, inn, undir = from_arcs(n, arcs)
                C = [sum(1 << i for i in range(n) if col[i] == c) for c in range(k)]
                # Build quotient T: a -> b iff C[b] subseteq N^+(C[a])
                T_out = [0] * k
                for a in range(k):
                    na = nplus_closed(out, C[a])
                    for b in range(k):
                        if a != b and (na & C[b]) == C[b]:
                            T_out[a] |= 1 << b
                for a in range(k):
                    for b in range(a + 1, k):
                        assert ((T_out[a] >> b) & 1) or ((T_out[b] >> a) & 1), "Quotient T not semicomplete!"
                best_c = max(range(k), key=lambda c: T_out[c].bit_count())
                assert T_out[best_c].bit_count() >= (2 if k == 5 else 3)
                S1 = C[best_c]
                assert is_qk(n, out, S1), "C[best_c] must be a QK"
                rem = ((1 << n) - 1) & ~nplus_closed(out, S1)
                assert is_bipartite(n, undir, rem), "Remainder must be bipartite"
                K = find_out_kernel(n, out, undir, rem)
                assert K is not None
                S2 = K | (S1 & ~(nplus_closed(out, K) & ~K))
                assert is_qk(n, out, S2)
                assert (nplus_closed(out, S1) | nplus_closed(out, S2)) == (1 << n) - 1

    # 4. Sharpness at k=7: Paley_7 fails Out-Kernel Remainder
    p7_arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    n7, out7, inn7, undir7 = from_arcs(7, p7_arcs)
    for q in enumerate_qks(n7, out7, undir7):
        rem7 = ((1 << 7) - 1) & ~nplus_closed(out7, q)
        assert find_out_kernel(n7, out7, undir7, rem7) is None

    print("[PASS] Suite 3: Theorems 2.3 (Universal OKP 1-Cover QK) & 2.1 (Complete k<=6 Partite Bipartite Remainder, sharp at Paley_7) verified.")


def suite4_refuted_5col_mechanisms():
    # 1. Refuted 4-col C_i-lift Bipartite Remainder (n=10)
    col_4b = [0, 1, 2, 3, 0, 1, 2, 3, 0, 1]
    out_4b = [680, 129, 11, 354, 46, 4, 275, 852, 514, 92]
    n, out, inn, undir = from_masks(out_4b)
    assert is_oriented(n, out, inn)
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                assert col_4b[u] != col_4b[v]
    for c in range(4):
        Ci = sum(1 << i for i in range(n) if col_4b[i] == c)
        R = ((1 << n) - 1) & ~nplus_closed(out, Ci)
        for K in enumerate_qks(n, out, undir, R):
            S1 = K | (Ci & ~(nplus_closed(out, K) & ~K))
            assert is_qk(n, out, S1)
            rem = ((1 << n) - 1) & ~nplus_closed(out, S1)
            assert not is_bipartite(n, undir, rem)

    # 2. Refuted 5-col P2 (<= 2 given colors remaining, n=15)
    col_5p2 = [0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4]
    out_5p2 = [26890, 9632, 10794, 4304, 4423, 512, 16673, 81, 21152, 5194, 6404, 28816, 99, 5776, 1038]
    n, out, inn, undir = from_masks(out_5p2)
    assert is_oriented(n, out, inn)
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                assert col_5p2[u] != col_5p2[v]
    qks = enumerate_qks(n, out, undir)
    assert len(qks) > 0
    for q in qks:
        rem = ((1 << n) - 1) & ~nplus_closed(out, q)
        cmask = 0
        for i in range(n):
            if (rem >> i) & 1:
                cmask |= 1 << col_5p2[i]
        assert cmask.bit_count() >= 3

    print("[PASS] Suite 4: Exact minimal refutations of 4-col C_i-lift (n=10) and 5-col P2 (n=15) verified.")


if __name__ == "__main__":
    suite1_kernel_pivot_exclusion()
    suite2_ch1_any_refutation_and_hd3()
    suite3_thm23_and_thm21()
    suite4_refuted_5col_mechanisms()
    print("ALL 4 SUITES PASSED.")
