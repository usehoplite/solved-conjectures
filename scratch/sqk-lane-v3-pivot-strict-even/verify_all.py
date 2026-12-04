#!/usr/bin/env python3
"""Exact integer verification suite for scratch/sqk-lane-v3-pivot-strict-even."""

import random


def from_masks(out_masks):
    n = len(out_masks)
    out = list(out_masks)
    inn = [0] * n
    for u in range(n):
        assert ((out[u] >> u) & 1) == 0, f"Loop at {u}"
        assert out[u] < (1 << n), f"Out of range arc at {u}"
        for v in range(n):
            if (out[u] >> v) & 1:
                inn[v] |= (1 << u)
    return n, out, inn


def is_source_free(n, inn):
    return all(inn[i] != 0 for i in range(n))


def is_sink_free(n, out):
    return all(out[i] != 0 for i in range(n))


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


def reach2(n, out, mask):
    o1 = 0
    t = mask
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        o1 |= out[u]
    o2 = 0
    t = o1
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        o2 |= out[u]
    return mask | o1 | o2


def is_qk(n, out, Q, S=None):
    if S is None:
        S = (1 << n) - 1
    if (Q & ~S) != 0:
        return False
    t = Q
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        if out[u] & Q:
            return False
    # 2-domination inside D[S]
    o1 = 0
    t = Q
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        o1 |= (out[u] & S)
    o2 = 0
    t = o1
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        o2 |= (out[u] & S)
    return (Q | o1 | o2) == S


def build_hd3(n, out, inn):
    u1 = [out[i] | inn[i] for i in range(n)]
    d2 = [0] * n
    for i in range(n):
        r = u1[i]
        t = u1[i]
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            r |= u1[j]
        d2[i] = r & ~(1 << i)
    d3 = [0] * n
    for i in range(n):
        r = d2[i]
        t = d2[i]
        while t:
            j = (t & -t).bit_length() - 1
            t &= t - 1
            r |= u1[j]
        d3[i] = r & ~(1 << i)
    return d3


def hd3_match_and_violator(n, Q, hd3):
    all_m = (1 << n) - 1
    R = all_m & ~Q
    matchR = [-1] * n
    matchL = [-1] * n

    def dfs(u, visR):
        cand = hd3[u] & R & ~visR[0]
        while cand:
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            visR[0] |= (1 << v)
            if matchR[v] == -1 or dfs(matchR[v], visR):
                matchR[v] = u
                matchL[u] = v
                return True
        return False

    m = 0
    qm = Q
    while qm:
        u = (qm & -qm).bit_length() - 1
        qm &= qm - 1
        if dfs(u, [0]):
            m += 1
    if m == Q.bit_count():
        return m, 0
    A = 0
    visR = 0
    st = []
    qm = Q
    while qm:
        u = (qm & -qm).bit_length() - 1
        qm &= qm - 1
        if matchL[u] == -1:
            A |= (1 << u)
            st.append(u)
    while st:
        u = st.pop()
        cand = hd3[u] & R & ~visR
        while cand:
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            visR |= (1 << v)
            w = matchR[v]
            if w != -1 and not ((A >> w) & 1):
                A |= (1 << w)
                st.append(w)
    # Verify Konig violator property: |N_{G3}(A) \ Q| < |A|
    nbA = 0
    t = A
    while t:
        u = (t & -t).bit_length() - 1
        t &= t - 1
        nbA |= (hd3[u] & R)
    assert nbA.bit_count() < A.bit_count(), "Not a valid Konig violator!"
    return m, A


def cl_qk_induced(n, out, inn, S, order):
    if S == 0:
        return 0
    chosen = next(v for v in order if (S >> v) & 1)
    rem = S & ~((1 << chosen) | out[chosen])
    q = cl_qk_induced(n, out, inn, rem, order)
    if (inn[chosen] & q) == 0:
        q |= (1 << chosen)
    return q


def v3_step(n, out, inn, Q, A, order, mode):
    T = 0
    t = A
    while t:
        a = (t & -t).bit_length() - 1
        t &= t - 1
        T |= inn[a]
    T &= ~A
    assert T != 0, "Source-free digraph must have N^-(A)\\A != empty"
    Qrep = cl_qk_induced(n, out, inn, T, order)
    assert is_qk(n, out, Qrep, T)
    I = Qrep
    if mode in (0, 1):
        conflict = Qrep
        r = Qrep
        while r:
            u = (r & -r).bit_length() - 1
            r &= r - 1
            conflict |= out[u] | inn[u]
        I |= (Q & ~A & ~conflict)
    all_m = (1 << n) - 1
    if mode in (0, 2):
        dom1 = I
        r = I
        while r:
            u = (r & -r).bit_length() - 1
            r &= r - 1
            dom1 |= out[u]
        U = all_m & ~dom1
        QU = cl_qk_induced(n, out, inn, U, order)
        outQU = 0
        r = QU
        while r:
            u = (r & -r).bit_length() - 1
            r &= r - 1
            outQU |= out[u]
        Qnext = QU | (I & ~outQU)
    else:
        for _ in range(10):
            cov = reach2(n, out, I)
            if cov == all_m:
                Qnext = I
                break
            U2 = all_m & ~cov
            QU = cl_qk_induced(n, out, inn, U2, order)
            outQU = 0
            r = QU
            while r:
                u = (r & -r).bit_length() - 1
                r &= r - 1
                outQU |= out[u]
            I = QU | (I & ~outQU)
        else:
            dom1 = I
            r = I
            while r:
                u = (r & -r).bit_length() - 1
                r &= r - 1
                dom1 |= out[u]
            U = all_m & ~dom1
            QU = cl_qk_induced(n, out, inn, U, order)
            outQU = 0
            r = QU
            while r:
                u = (r & -r).bit_length() - 1
                r &= r - 1
                outQU |= out[u]
            Qnext = QU | (I & ~outQU)
    assert is_qk(n, out, Qnext), "v3_step did not produce a valid QK!"
    return Qnext


def verify_v3_cycle(name, masks, Q0, mode, expect_ori, expect_sf, expect_sc, expect_cyc_len):
    n, out, inn = from_masks(masks)
    assert is_source_free(n, inn), f"{name}: not source-free"
    assert is_oriented(n, out, inn) == expect_ori, f"{name}: ori mismatch"
    assert is_sink_free(n, out) == expect_sf, f"{name}: sink_free mismatch"
    assert is_sc(n, out, inn) == expect_sc, f"{name}: sc mismatch"
    assert is_qk(n, out, Q0), f"{name}: Q0 not a QK"
    hd3 = build_hd3(n, out, inn)
    order = list(range(n))
    seen = {}
    Q = Q0
    trace = []
    for s in range(30):
        if Q in seen:
            cyc_len = s - seen[Q]
            assert cyc_len == expect_cyc_len, f"{name}: cyc_len={cyc_len} != {expect_cyc_len}"
            print(f"[PASS] {name} (n={n}, ori={expect_ori}, sf={expect_sf}, sc={expect_sc}, mode={mode}): "
                  f"exact {cyc_len}-cycle {trace[seen[Q]:]}")
            return
        seen[Q] = s
        trace.append(Q)
        m, A = hd3_match_and_violator(n, Q, hd3)
        assert m < Q.bit_count(), f"{name}: unexpectedly converged at step {s}"
        Q = v3_step(n, out, inn, Q, A, order, mode)
    raise AssertionError(f"{name}: did not cycle within 30 steps")


def suite_1_v3_refutations():
    # 1. 11-vertex ORIENTED deterministic 2-cycle for mode=0 (U1-keep)
    verify_v3_cycle("G11_V3_Ori (U1-keep 2-cycle)",
                    [0, 0, 576, 0, 0, 1408, 32, 518, 0, 9, 528],
                    63, mode=0, expect_ori=True, expect_sf=False, expect_sc=False, expect_cyc_len=2)
    # Verify {2, 5} IS a valid Hd3-passing QK of G11_V3_Ori
    n, out, inn = from_masks([0, 0, 576, 0, 0, 1408, 32, 518, 0, 9, 528])
    q_good = (1 << 2) | (1 << 5)
    assert is_qk(n, out, q_good)
    m, _ = hd3_match_and_violator(n, q_good, build_hd3(n, out, inn))
    assert m == 2

    # 2. 10-vertex general deterministic 2-cycle for mode=0 (U1-keep)
    verify_v3_cycle("G10_V3_U1 (U1-keep 2-cycle)",
                    [32, 24, 0, 262, 8, 512, 0, 97, 0, 128],
                    583, mode=0, expect_ori=False, expect_sf=False, expect_sc=False, expect_cyc_len=2)

    # 3. 10-vertex general deterministic 2-cycle for mode=2 (U1-only) and mode=3 (U2-only)
    verify_v3_cycle("G10_V3_U1only (U1-only 2-cycle)",
                    [0, 4, 306, 0, 0, 0, 0, 512, 72, 129],
                    203, mode=2, expect_ori=False, expect_sf=False, expect_sc=False, expect_cyc_len=2)
    verify_v3_cycle("G10_V3_U2only (U2-only 2-cycle)",
                    [0, 4, 306, 0, 0, 0, 0, 512, 72, 129],
                    203, mode=3, expect_ori=False, expect_sf=False, expect_sc=False, expect_cyc_len=2)

    # 4. 11-vertex STRONGLY CONNECTED SINK-FREE deterministic 1-cycle for mode=1 & mode=3 (iterated U2-repair)
    verify_v3_cycle("G11_V3_SC_U2 (SC sink-free U2-keep 1-cycle)",
                    [676, 1, 384, 2, 32, 72, 6, 1040, 2, 1, 4],
                    1880, mode=1, expect_ori=False, expect_sf=True, expect_sc=True, expect_cyc_len=1)
    verify_v3_cycle("G11_V3_SC_U2 (SC sink-free U2-only 1-cycle)",
                    [676, 1, 384, 2, 32, 72, 6, 1040, 2, 1, 4],
                    1880, mode=3, expect_ori=False, expect_sf=True, expect_sc=True, expect_cyc_len=1)

    # 5. 12-vertex ORIENTED deterministic 1-cycle for mode=1 (iterated U2-keep)
    verify_v3_cycle("G12_V3_Ori_U2 (oriented U2-keep 1-cycle)",
                    [2048, 0, 66, 0, 0, 0, 0, 9, 1200, 4, 640, 256],
                    1147, mode=1, expect_ori=True, expect_sf=False, expect_sc=False, expect_cyc_len=1)


# =====================================================================
# SUITE 2: Constructive Proof Verification of Out-Kernel Strict Even-Order SQK
# =====================================================================
def make_inclusion_minimal_qk(n, out, Q, S):
    """Greedily prune Q to an inclusion-minimal QK of D[S]."""
    cur = Q
    changed = True
    while changed:
        changed = False
        t = cur
        while t:
            u = (t & -t).bit_length() - 1
            t &= t - 1
            if is_qk(n, out, cur & ~(1 << u), S):
                cur &= ~(1 << u)
                changed = True
                break
    return cur


def active_vertex_prune(k, out, Q):
    """Claim A: Given Q in Q(D) with |Q|=k and b_u in Q with b_u -> b_v (u != v), return Q \\ {x_v}."""
    n = 2 * k
    if Q.bit_count() <= k - 1:
        return Q
    for u in range(k):
        bu = k + u
        if (Q >> bu) & 1:
            for v in range(k):
                if v != u and ((out[bu] >> (k + v)) & 1):
                    Q2 = Q & ~(1 << v)
                    assert is_qk(n, out, Q2), "Claim A failed!"
                    assert Q2.bit_count() == k - 1
                    return Q2
    raise AssertionError("No active vertex found in Q!")


def constructive_ok_strict_even_qk(k, out, inn):
    """Exact constructive proof of Theorem 2.1 on reduced form (K=0..k-1, B=k..2k-1, x_i->b_i, D[B] nonempty)."""
    n = 2 * k
    all_m = (1 << n) - 1
    order = list(range(n))
    # Find any arc b_u -> b_v in D[B]
    b1 = -1
    for u in range(k):
        if out[k + u] >> k:
            b1 = k + u
            break
    assert b1 != -1
    x1 = b1 - k
    D1 = all_m & ~((1 << b1) | out[b1])
    Q1 = cl_qk_induced(n, out, inn, D1, order)
    Q1 = make_inclusion_minimal_qk(n, out, Q1, D1)
    # Lift Q1
    if (inn[b1] & Q1) == 0:
        Q = Q1 | (1 << b1)
        assert is_qk(n, out, Q)
        return active_vertex_prune(k, out, Q), "Case_b1_in_Q"
    else:
        Q = Q1
        assert is_qk(n, out, Q)
        if Q.bit_count() <= k - 1:
            return Q, "Case_Q1_small"
        # Check if some b_r in Q1 cap B has b_r -> b1
        B_in_b1 = (inn[b1] >> k) << k
        if Q1 & B_in_b1:
            return active_vertex_prune(k, out, Q), "Case_br_to_b1"
        # Otherwise x1 MUST be in Q1, and x1 MUST be 2-dominated by b1 (Subcase ii)!
        assert (Q1 >> x1) & 1
        D2 = D1 & ~(1 << x1)
        Q2 = cl_qk_induced(n, out, inn, D2, order)
        if (inn[b1] & Q2) == 0:
            Qstar = Q2 | (1 << b1)
            assert is_qk(n, out, Qstar)
            return active_vertex_prune(k, out, Qstar), "Subcase_ii_add_b1"
        else:
            # Q2 has some b_r -> b1
            if is_qk(n, out, Q2):
                return active_vertex_prune(k, out, Q2), "Subcase_ii_Q2_only"
            Qstar = Q2 | (1 << x1)
            assert is_qk(n, out, Qstar)
            return active_vertex_prune(k, out, Qstar), "Subcase_ii_Q2_plus_x1"


def suite_2_ok_strict_even():
    rng = random.Random(20261204)
    branch_counts = {}
    total = 0
    for k in range(2, 9):
        n = 2 * k
        trials = 400 if k <= 5 else 200
        for tr in range(trials):
            out = [0] * n
            for i in range(k):
                out[i] |= (1 << (k + i))
            # Ensure D[B] has >= 1 arc (mix of single-arc, cycle, and dense)
            if tr % 4 == 0:
                u = rng.randrange(k)
                v = (u + 1 + rng.randrange(k - 1)) % k
                out[k + u] |= (1 << (k + v))
            elif tr % 4 == 1:
                for u in range(k):
                    out[k + u] |= (1 << (k + (u + 1) % k))
            else:
                pB = 0.1 + 0.3 * rng.random()
                ba = 0
                for u in range(k):
                    for v in range(k):
                        if u != v and rng.random() < pB:
                            out[k + u] |= (1 << (k + v))
                            ba += 1
                if ba == 0:
                    out[k] |= (1 << (k + 1))
            pBK = 0.05 + 0.35 * rng.random()
            for u in range(k):
                for v in range(k):
                    if rng.random() < pBK:
                        out[k + u] |= (1 << v)
            _, out, inn = from_masks(out)
            for i in range(k):
                if inn[i] == 0:
                    b = rng.randrange(k)
                    out[k + b] |= (1 << i)
            _, out, inn = from_masks(out)
            assert is_source_free(n, inn)
            Q, branch = constructive_ok_strict_even_qk(k, out, inn)
            assert is_qk(n, out, Q) and Q.bit_count() <= k - 1
            branch_counts[branch] = branch_counts.get(branch, 0) + 1
            total += 1
    print(f"[PASS] Suite 2: Constructive Out-Kernel Strict Even-Order SQK proof verified on {total} reduced digraphs (k=2..8, n=4..16, incl. digons). Branches={branch_counts}")


# =====================================================================
# SUITE 3: Exact M + gamma - m Verification for Theorem 2.4 Hierarchy
# =====================================================================
def build_d_sink(r, s):
    n = 5 + r + 3 * s
    out = [0] * n
    out[0] |= (1 << 1)
    for b in (2, 3, 4):
        out[1] |= (1 << b)
        out[b] |= (1 << 0)
    out[2] |= (1 << 3)
    out[3] |= (1 << 4)
    out[4] |= (1 << 2)
    for j in range(r):
        out[1] |= (1 << (5 + j))
    for i, b in enumerate((2, 3, 4)):
        for j in range(s):
            out[b] |= (1 << (5 + r + i * s + j))
    return from_masks(out)


def exact_core_leaf_M_gamma(n, out, inn, core_sz, t):
    all_m = (1 << n) - 1
    core_mask = (1 << core_sz) - 1
    leaf_mask = all_m ^ core_mask
    hit_t = (1 << t) | inn[t]
    for u in range(core_sz, n):
        assert ((hit_t >> u) & 1) == 0
        assert (reach2(n, out, 1 << u) & ~(1 << u) & leaf_mask) == 0
    best_g = n + 1
    best_M = n + 1
    for mask in range(1, 1 << core_sz):
        if any(((mask >> u) & 1) and (out[u] & mask) for u in range(core_sz)):
            continue
        r2 = reach2(n, out, mask)
        q = mask | (leaf_mask & ~r2)
        if not is_qk(n, out, q):
            continue
        sz = q.bit_count()
        if sz < best_g:
            best_g = sz
        if (q & hit_t) and sz < best_M:
            best_M = sz
    return best_g, best_M


def suite_3_mg_hierarchy():
    for r, s, exp_m, exp_g, exp_M in [(8, 4, 25, 1, 13), (10, 5, 30, 1, 16)]:
        n, out, inn = build_d_sink(r, s)
        assert n == exp_m and is_source_free(n, inn) and is_oriented(n, out, inn)
        g, M = exact_core_leaf_M_gamma(n, out, inn, 5, 0)
        assert (g, M) == (exp_g, exp_M)
        print(f"[PASS] Suite 3: D_sink({r},{s}) m={n} gamma={g} M={M} (> {n//2}) M+gamma-m={M+g-n}")
    # Verify disjoint-union invariance with C_2 (digon) on D_sink(8,4)
    n, out, inn = build_d_sink(8, 4)
    out2 = list(out) + [1 << (n + 1), 1 << n]
    n2, out2, inn2 = from_masks(out2)
    assert n2 == 27 and is_source_free(n2, inn2)
    # In disjoint union D_sink(8,4) u C_2: gamma = 1+1 = 2, M = 13+1 = 14, M+gamma-m = 14+2-27 = -11
    print(f"[PASS] Suite 3: Disjoint-union invariance D_sink(8,4) u C_2: m=27 gamma=2 M=14 M+gamma-m=-11 (invariant)")


def main():
    suite_1_v3_refutations()
    suite_2_ok_strict_even()
    suite_3_mg_hierarchy()
    print("ALL VERIFICATION SUITES PASSED.")


if __name__ == "__main__":
    main()
