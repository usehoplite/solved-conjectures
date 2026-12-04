#!/usr/bin/env python3
r"""
Exact integer / Fraction verification suite for:
  scratch/sqk-lane-oriented-a5-proof/REPORT.md
Verifies:
  [PASS 1] Target 1: Sharp Refutation of Oriented A5-pruned(opt-IS) <= 1/2
           on finite loopless oriented source-free tournament-core sink-Q digraphs:
           - T32_A5_CE (|U|=32, |Q|=30, |V|=62): exact A5-pruned = 443/884 > 1/2 (val_FSQK <= 72/221)
           - T34_A5_CE (|U|=34, |Q|=31, |V|=65, uniform m=5): exact A5-pruned = 115/229 > 1/2 (limit 18/35)
           - T8_Base (n0=8): exact p_K(N^-(6)) = 2/5 < 1/2, asymptotic A5-pruned = 58/115 > 1/2
           - In-King Dominance Lemma verified on 210 random source-free tournaments (n=6..12)
  [PASS 2] Target 2: Kernel-Covered & Iterated Blocker-Avoidance Lifts (incl. digons) & Sharp Obstructions:
           - Theorem 2.2 (Kernel-Covered Blocker-Avoidance) & Corollary 2.2A (Universal |B(S)| <= 2):
             verified constructively on 500 random digraphs (sources & digons allowed) with |B|=2
             and on G10_IterLift (0/3 Lane 58 Thm 1.2A vs 3/3 Theorem 2.1/2.2, w=1/3 < 1/2)
           - Digon-containing k=2 Iterated Lift exact verification (< 1/2)
           - Exhaustive n=4 check (all 4,096 digraphs incl. digons): 0 fails for U=V\Q, exact min n=4 for U=N^-(Q)
           - Sharp |B|=3 boundary: 6v source-free C_3^+ (B subseteq N^+(W), 0/3 B-avoiding QKs)
"""

import random
from fractions import Fraction


def is_source_free(n, adj):
    return all(any((adj[u] >> v) & 1 for u in range(n)) for v in range(n))


def is_oriented_loopless(n, adj):
    for i in range(n):
        if (adj[i] >> i) & 1:
            return False
        for j in range(i + 1, n):
            if ((adj[i] >> j) & 1) and ((adj[j] >> i) & 1):
                return False
    return True


def is_tournament(n, adj):
    if not is_oriented_loopless(n, adj):
        return False
    for i in range(n):
        for j in range(i + 1, n):
            if (((adj[i] >> j) & 1) + ((adj[j] >> i) & 1)) != 1:
                return False
    return True


def two_kings(n, adj, subset_mask):
    kings = 0
    for x in range(n):
        if not ((subset_mask >> x) & 1):
            continue
        out1 = adj[x] & subset_mask
        out2 = out1 | (1 << x)
        tmp = out1
        while tmp:
            lsb = tmp & -tmp
            y = lsb.bit_length() - 1
            out2 |= (adj[y] & subset_mask)
            tmp ^= lsb
        if (out2 & subset_mask) == subset_mask:
            kings |= (1 << x)
    return kings


def compute_K_in(n, adj):
    K_in = 0
    for u in range(n):
        in_u = 0
        for v in range(n):
            if (adj[v] >> u) & 1:
                in_u |= (1 << v)
        if in_u:
            K_in |= two_kings(n, adj, in_u)
    return K_in


def make_reg_tourney(m):
    assert m % 2 == 1 and m >= 1
    a = [0] * m
    half = (m - 1) // 2
    for i in range(m):
        for d in range(1, half + 1):
            a[i] |= (1 << ((i + d) % m))
    return a


def blowup_tournament(n0, adj0, sizes, W_block):
    offsets = []
    cur = 0
    for s in sizes:
        offsets.append(cur)
        cur += s
    N = cur
    adj = [0] * N
    w_prime = [Fraction(0)] * N
    for u in range(n0):
        ru = make_reg_tourney(sizes[u])
        for a in range(sizes[u]):
            w_prime[offsets[u] + a] = W_block[u] / sizes[u]
            for b in range(sizes[u]):
                if (ru[a] >> b) & 1:
                    adj[offsets[u] + a] |= (1 << (offsets[u] + b))
        for v in range(n0):
            if u != v and ((adj0[u] >> v) & 1):
                for a in range(sizes[u]):
                    for b in range(sizes[v]):
                        adj[offsets[u] + a] |= (1 << (offsets[v] + b))
    return N, adj, w_prime, offsets


def npp_closed(n, adj, S):
    n1 = 0
    tmp = S
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        n1 |= adj[u]
        tmp ^= lsb
    n2 = S | n1
    tmp = n1
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        n2 |= adj[u]
        tmp ^= lsb
    return n2


def is_valid_qk(n, adj, F):
    tmp = F
    while tmp:
        lsb = tmp & -tmp
        v = lsb.bit_length() - 1
        if adj[v] & F:
            return False
        tmp ^= lsb
    return npp_closed(n, adj, F) == (1 << n) - 1


def verify_tournament_sinkQ_a5_pruned(N, adj_T, w_prime, z_idx, expected_a5, expected_fstar):
    r"""
    Build the exact compact sink-Q digraph D = (T')^+ with U = {0..N-1} and
    Q = {q_v : w_prime[v] > 0}, and verify DIRECTLY from the definition of A5-pruned(opt-IS).
    """
    assert is_tournament(N, adj_T)
    assert is_source_free(N, adj_T)
    assert sum(w_prime) == Fraction(1)
    assert all(x >= 0 for x in w_prime)

    q_owners = [v for v in range(N) if w_prime[v] > 0]
    nD = N + len(q_owners)
    owner_to_q = {v: N + idx for idx, v in enumerate(q_owners)}
    adjD = [0] * nD
    for u in range(N):
        adjD[u] = adj_T[u]
        if u in owner_to_q:
            adjD[u] |= (1 << owner_to_q[u])

    assert is_oriented_loopless(nD, adjD)
    assert is_source_free(nD, adjD)
    Q_mask = sum(1 << (N + idx) for idx in range(len(q_owners)))
    for q in range(N, nD):
        assert (adjD[q] & Q_mask) == 0

    w_Q = {N + idx: w_prime[v] for idx, v in enumerate(q_owners)}
    assert sum(w_Q.values()) == Fraction(1)

    min_a5 = Fraction(2)
    seen_K_in = 0
    total_pairs = 0
    for u in range(N):
        in_u = sum(1 << v for v in range(N) if (adj_T[v] >> u) & 1)
        assert in_u != 0
        kings_u = two_kings(N, adj_T, in_u)
        assert kings_u != 0
        seen_K_in |= kings_u
        H1_mask = ((1 << nD) - 1) ^ ((1 << u) | adjD[u])
        tmp = kings_u
        while tmp:
            lsb = tmp & -tmp
            x = lsb.bit_length() - 1
            tmp ^= lsb
            total_pairs += 1
            assert (adj_T[x] >> u) & 1
            Qp = (1 << x)
            for v in q_owners:
                if v == u or v == x:
                    continue
                if ((adj_T[u] >> v) & 1) or (((in_u >> v) & 1) and ((adj_T[v] >> x) & 1)):
                    Qp |= (1 << owner_to_q[v])
            assert (Qp & ~H1_mask) == 0
            assert is_valid_qk(nD, adjD, Qp)
            F_min = (1 << x)
            wt = Fraction(0)
            for v in q_owners:
                if (adj_T[v] >> x) & 1:
                    F_min |= (1 << owner_to_q[v])
                    wt += w_prime[v]
            assert (F_min & ~Qp) == 0
            assert is_valid_qk(nD, adjD, F_min)
            cov_x = w_prime[x] + sum(w_prime[v] for v in range(N) if (adj_T[x] >> v) & 1)
            assert wt == Fraction(1) - cov_x
            t2 = F_min
            while t2:
                l2 = t2 & -t2
                t2 ^= l2
                assert not is_valid_qk(nD, adjD, F_min ^ l2)
            if wt < min_a5:
                min_a5 = wt

    assert ((seen_K_in >> z_idx) & 1) == 0
    assert min_a5 == expected_a5
    assert min_a5 > Fraction(1, 2)

    F_star = (1 << z_idx)
    wt_star = Fraction(0)
    for v in q_owners:
        if (adj_T[v] >> z_idx) & 1:
            F_star |= (1 << owner_to_q[v])
            wt_star += w_prime[v]
    assert is_valid_qk(nD, adjD, F_star)
    assert wt_star == expected_fstar
    assert wt_star < Fraction(1, 2)
    return nD, len(q_owners), seen_K_in.bit_count(), total_pairs


def all_qks(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    qks = []
    def bt(idx, cur, forb):
        if idx == k:
            out1 = 0
            tmp = cur
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                out1 |= (adj[v] & mask)
                tmp ^= lsb
            out2 = cur | out1
            tmp = out1
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                out2 |= (adj[v] & mask)
                tmp ^= lsb
            if (out2 & mask) == mask:
                qks.append(cur)
            return
        v = verts[idx]
        bt(idx + 1, cur, forb)
        if not ((forb >> v) & 1) and (adj[v] & cur) == 0:
            bt(idx + 1, cur | (1 << v), forb | (adj[v] & mask))
    bt(0, 0, 0)
    return qks


def all_indep_sets(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    res = []
    def bt(idx, cur, forb):
        if idx == k:
            if cur:
                res.append(cur)
            return
        v = verts[idx]
        bt(idx + 1, cur, forb)
        if not ((forb >> v) & 1) and (adj[v] & cur) == 0:
            bt(idx + 1, cur | (1 << v), forb | (adj[v] & mask))
    bt(0, 0, 0)
    return res


def construct_b2_avoiding_qk(n, adj, b1, b2):
    """Constructive implementation of Theorem 2.2 / Corollary 2.2A for |B| = 2."""
    B = (1 << b1) | (1 << b2)
    W = ((1 << n) - 1) ^ B
    t1 = next(w for w in range(n) if ((W >> w) & 1) and ((adj[w] >> b1) & 1))
    t2 = next(w for w in range(n) if ((W >> w) & 1) and ((adj[w] >> b2) & 1))
    T = (1 << t1) | (1 << t2)
    n1_T = T | adj[t1] | adj[t2]
    H_star = ((1 << n) - 1) ^ n1_T
    q0_list = all_qks(n, adj, H_star)
    assert len(q0_list) > 0
    Q0 = q0_list[0]
    out_Q0 = 0
    for v in range(n):
        if (Q0 >> v) & 1:
            out_Q0 |= adj[v]
    T_rem = T & ~out_Q0
    # Compute kernel K of H[T_rem] (|T_rem| <= 2, always kernel-perfect!)
    rem_verts = [v for v in range(n) if (T_rem >> v) & 1]
    if len(rem_verts) == 0:
        K = 0
    elif len(rem_verts) == 1:
        K = 1 << rem_verts[0]
    else:
        u, v = rem_verts
        if (adj[u] >> v) & 1:
            K = 1 << u
        elif (adj[v] >> u) & 1:
            K = 1 << v
        else:
            K = (1 << u) | (1 << v)
    Qp = Q0 | K
    assert (Qp & B) == 0
    assert is_valid_qk(n, adj, Qp)
    return Qp


def main():
    # =========================================================================
    # [PASS 1] Target 1: Sharp Refutation of Oriented A5-pruned(opt-IS) <= 1/2
    # =========================================================================
    adj_T10 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]
    assert is_tournament(10, adj_T10) and is_source_free(10, adj_T10)
    K_T10 = compute_K_in(10, adj_T10)
    assert K_T10 == 1007  # all vertices except z = 4

    # 1A. Compact Witness T32_A5_CE (|U|=32, |Q|=30, |V|=62)
    sizes_32 = [1, 1, 5, 5, 1, 1, 5, 5, 3, 5]
    W_32 = [
        Fraction(0), Fraction(5, 884), Fraction(155, 884), Fraction(95, 884),
        Fraction(63, 442), Fraction(0), Fraction(155, 884), Fraction(40, 221),
        Fraction(45, 442), Fraction(49, 442),
    ]
    N32, adj32, wp32, off32 = blowup_tournament(10, adj_T10, sizes_32, W_32)
    nD32, nQ32, k32, pairs32 = verify_tournament_sinkQ_a5_pruned(
        N32, adj32, wp32, off32[4], Fraction(443, 884), Fraction(72, 221)
    )

    # 1B. Uniform m=5 Witness T34_A5_CE (|U|=34, |Q|=31, |V|=65)
    sizes_34 = [1, 1, 5, 5, 1, 1, 5, 5, 5, 5]
    W_34 = [
        Fraction(0), Fraction(0), Fraction(40, 229), Fraction(25, 229),
        Fraction(34, 229), Fraction(0), Fraction(40, 229), Fraction(40, 229),
        Fraction(25, 229), Fraction(25, 229),
    ]
    N34, adj34, wp34, off34 = blowup_tournament(10, adj_T10, sizes_34, W_34)
    nD34, nQ34, k34, pairs34 = verify_tournament_sinkQ_a5_pruned(
        N34, adj34, wp34, off34[4], Fraction(115, 229), Fraction(75, 229)
    )

    # 1C. Verify exact asymptotic limit 18/35 on T10 (W_inf)
    W_inf = [
        Fraction(0), Fraction(0), Fraction(6, 35), Fraction(4, 35),
        Fraction(1, 7), Fraction(0), Fraction(6, 35), Fraction(6, 35),
        Fraction(4, 35), Fraction(4, 35),
    ]
    assert sum(W_inf) == Fraction(1)
    for x in range(10):
        if (K_T10 >> x) & 1:
            lim_cov = Fraction(1, 2) * W_inf[x] + sum(W_inf[v] for v in range(10) if (adj_T10[x] >> v) & 1)
            assert lim_cov <= Fraction(17, 35)

    # 1D. Verify smallest base tournament T8_Base (n0=8, z=6 not in K_in, p_K(N^-(6))=2/5 < 1/2)
    adj_T8 = [162, 148, 81, 103, 9, 86, 19, 124]
    assert is_tournament(8, adj_T8) and is_source_free(8, adj_T8)
    K_T8 = compute_K_in(8, adj_T8)
    assert K_T8 == 0b10111111
    pK_T8 = {0: Fraction(1, 5), 1: Fraction(1, 5), 2: Fraction(0), 3: Fraction(1, 5),
             4: Fraction(1, 5), 5: Fraction(0), 7: Fraction(1, 5)}
    assert sum(pK_T8.values()) == Fraction(1)
    for v in pK_T8:
        in_w = sum(pK_T8[u] for u in pK_T8 if (adj_T8[u] >> v) & 1)
        out_w = sum(pK_T8[u] for u in pK_T8 if (adj_T8[v] >> u) & 1)
        assert in_w >= out_w
    cov_z6 = sum(pK_T8[u] for u in pK_T8 if (adj_T8[u] >> 6) & 1)
    assert cov_z6 == Fraction(2, 5) < Fraction(1, 2)
    W_T8_inf = [
        Fraction(6, 23), Fraction(14, 115), Fraction(0), Fraction(16, 115),
        Fraction(22, 115), Fraction(0), Fraction(1, 23), Fraction(28, 115),
    ]
    assert sum(W_T8_inf) == Fraction(1)
    for x in range(8):
        if (K_T8 >> x) & 1:
            lim_cov = Fraction(1, 2) * W_T8_inf[x] + sum(W_T8_inf[v] for v in range(8) if (adj_T8[x] >> v) & 1)
            assert lim_cov <= Fraction(57, 115)

    # 1E. Verify In-King Dominance Lemma on 210 random source-free tournaments (n=6..12)
    rng = random.Random(20261204)
    checked_dom = 0
    for n in range(6, 13):
        cnt = 0
        while cnt < 30:
            adj = [0] * n
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < 0.5:
                        adj[i] |= (1 << j)
                    else:
                        adj[j] |= (1 << i)
            if not is_source_free(n, adj):
                continue
            cnt += 1
            K = compute_K_in(n, adj)
            for z in range(n):
                if (K >> z) & 1:
                    continue
                for u in range(n):
                    if not ((adj[z] >> u) & 1):
                        continue
                    in_u = sum(1 << v for v in range(n) if (adj[v] >> u) & 1)
                    req = (1 << z) | (1 << u) | (adj[z] & in_u)
                    found_x = any(((K >> x) & 1) and ((adj[x] & req) == req) for x in range(n))
                    assert found_x
                    checked_dom += 1

    print("[PASS 1] Target 1 — Oriented A5-pruned(opt-IS) <= 1/2 SHARPLY REFUTED (exact Fraction):")
    print(f"   T32_A5_CE (|U|={N32}, |Q|={nQ32}, |V|={nD32}, |K_in|={k32}/{N32}, {pairs32} (u,x) lifts):")
    print(f"     exact A5-pruned(opt-IS) = 443/884 ({float(Fraction(443,884)):.6f}) > 1/2; val_FSQK <= 72/221 ({float(Fraction(72,221)):.6f})")
    print(f"   T34_A5_CE (|U|={N34}, |Q|={nQ34}, |V|={nD34}, uniform m=5, {pairs34} (u,x) lifts):")
    print(f"     exact A5-pruned(opt-IS) = 115/229 ({float(Fraction(115,229)):.6f}) > 1/2; val_FSQK <= 75/229; m->inf limit = 18/35")
    print(f"   T8_Base (n0=8, z=6 not in K_in): exact p_K(N^-(6)) = 2/5 < 1/2; m->inf limit = 58/115 > 1/2")
    print(f"   In-King Dominance Lemma: verified on {checked_dom} (z, u) pairs across 210 random sf tournaments (n=6..12)")

    # =========================================================================
    # [PASS 2] Target 2: Kernel-Covered & Iterated Blocker-Avoidance Lifts
    # =========================================================================
    # 2A. Constructive verification of Theorem 2.2 / Corollary 2.2A on 500 random digraphs (sources & digons allowed)
    b2_checked = 0
    while b2_checked < 500:
        n = rng.randint(4, 8)
        adj = [0] * n
        p = rng.uniform(0.15, 0.55)
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < p:
                    adj[i] |= (1 << j)
        W = ((1 << n) - 1) ^ 3
        if not all(any(((W >> w) & 1) and ((adj[w] >> b) & 1) for w in range(n)) for b in [0, 1]):
            continue
        construct_b2_avoiding_qk(n, adj, 0, 1)
        b2_checked += 1

    # 2B. G10_IterLift: oriented, source-free, n=10, Q={3,4,5}, U=N^-(Q)={0,1,2}
    adj10 = [0] * 10
    adj10[0] = (1 << 1) | (1 << 3)
    adj10[1] = (1 << 2) | (1 << 4)
    adj10[2] = (1 << 0) | (1 << 5)
    adj10[6] = (1 << 7) | (1 << 8)
    adj10[7] = (1 << 9)
    adj10[8] = (1 << 0) | (1 << 1) | (1 << 2)
    adj10[9] = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 6)
    assert is_oriented_loopless(10, adj10) and is_source_free(10, adj10)
    U10 = (1 << 0) | (1 << 1) | (1 << 2)
    w10 = {3: Fraction(1, 3), 4: Fraction(1, 3), 5: Fraction(1, 3)}
    wp10 = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)] + [Fraction(0)] * 7

    l1_sets = []
    k1_ok = 0
    k2_ok = 0
    for S in all_indep_sets(10, adj10, U10):
        n1 = S
        for u in range(10):
            if (S >> u) & 1:
                n1 |= (adj10[u] & U10)
        if sum(wp10[u] for u in range(10) if (n1 >> u) & 1) * 2 <= 1:
            continue
        l1_sets.append(S)
        H2 = ((1 << 10) - 1) ^ npp_closed(10, adj10, S)
        B1 = sum(1 << v for v in range(10) if ((H2 >> v) & 1) and (adj10[v] & S))
        ok1 = (B1 == 0) or any(
            (B1 & sum(adj10[v] for v in range(10) if (T >> v) & 1)) == B1
            for T in all_indep_sets(10, adj10, H2 ^ B1)
        )
        if ok1:
            k1_ok += 1
        S1 = 1 << 6
        assert (S1 & (H2 ^ B1)) == S1
        n1_h = adj10[6] & H2
        n2_h = S1 | n1_h
        for v in range(10):
            if (n1_h >> v) & 1:
                n2_h |= (adj10[v] & H2)
        assert (B1 & n2_h) == B1
        H3 = H2 ^ n2_h
        B2 = sum(1 << v for v in range(10) if ((H3 >> v) & 1) and (adj10[v] & S1))
        assert B2 == 0
        F = S | S1 | H3
        assert is_valid_qk(10, adj10, F)
        assert sum(w10[q] for q in w10 if (F >> q) & 1) == Fraction(1, 3) < Fraction(1, 2)
        k2_ok += 1
    assert len(l1_sets) == 3 and k1_ok == 0 and k2_ok == 3

    # 2C. Digon-containing k=2 / Kernel-Covered lift (G10_IterLift + digon 8<->9)
    adj10_digon = list(adj10)
    adj10_digon[8] |= (1 << 9)
    adj10_digon[9] |= (1 << 8)
    assert is_source_free(10, adj10_digon)
    F_dig = (1 << 0) | (1 << 6) | (1 << 5)
    assert is_valid_qk(10, adj10_digon, F_dig)
    assert sum(w10[q] for q in w10 if (F_dig >> q) & 1) == Fraction(1, 3) < Fraction(1, 2)

    # 2D. Exhaustive n=4 check (all 4,096 digraphs incl. digons)
    n4_fail_fullU = 0
    n4_fail_inU = 0
    for bits in range(1 << 12):
        adj = [0] * 4
        idx = 0
        for i in range(4):
            for j in range(4):
                if i == j:
                    continue
                if (bits >> idx) & 1:
                    adj[i] |= (1 << j)
                idx += 1
        if not is_source_free(4, adj):
            continue
        for Q in range(1, 15):
            if any(((Q >> q) & 1) and (adj[q] & Q) for q in range(4)):
                continue
            qs = [q for q in range(4) if (Q >> q) & 1]
            U_full = 15 ^ Q
            U_in = sum(1 << u for u in range(4) if ((U_full >> u) & 1) and (adj[u] & Q))
            for is_full, U in [(True, U_full), (False, U_in)]:
                wp = [Fraction(0)] * 4
                for q in qs:
                    ins = [u for u in range(4) if ((U >> u) & 1) and ((adj[u] >> q) & 1)]
                    for u in ins:
                        wp[u] += Fraction(1, len(qs) * len(ins))
                ok = False
                for S in all_indep_sets(4, adj, U):
                    n1 = S
                    for u in range(4):
                        if (S >> u) & 1:
                            n1 |= (adj[u] & U)
                    if sum(wp[u] for u in range(4) if (n1 >> u) & 1) * 2 <= 1:
                        continue
                    H2 = 15 ^ npp_closed(4, adj, S)
                    B = sum(1 << v for v in range(4) if ((H2 >> v) & 1) and (adj[v] & S))
                    if B == 0 or any((qp & B) == 0 for qp in all_qks(4, adj, H2)):
                        ok = True
                        break
                if not ok:
                    if is_full:
                        n4_fail_fullU += 1
                    else:
                        n4_fail_inU += 1
    assert n4_fail_fullU == 0 and n4_fail_inU == 216

    # 2E. Sharp |B|=3 boundary: 6-vertex source-free C_3^+ (B={3,4,5} subseteq N^+(W), 0/3 B-avoiding QKs)
    adj_h6 = [(1 << 1) | (1 << 3), (1 << 2) | (1 << 4), (1 << 0) | (1 << 5), 0, 0, 0]
    assert is_source_free(6, adj_h6)
    B_h6 = (1 << 3) | (1 << 4) | (1 << 5)
    qks_h6 = all_qks(6, adj_h6, 63)
    assert len(qks_h6) == 6 and all((q & B_h6) != 0 for q in qks_h6)

    print("[PASS 2] Target 2 — Kernel-Covered & Iterated Blocker-Avoidance Lifts (incl. digons):")
    print(f"   Theorem 2.2 / Corollary 2.2A (Universal |B|<=2): {b2_checked}/500 constructive random checks (sources & digons allowed)")
    print("   G10_IterLift separation: 0/3 (Lane 58 Thm 1.2A) vs 3/3 (Thm 2.1 k=2 & Thm 2.2, exact w=1/3 < 1/2)")
    print("   Digon-containing lift (G10_IterLift + digon 8<->9): verified valid QK F with w=1/3 < 1/2")
    print(f"   Exhaustive n=4 (all 4,096 digraphs incl. digons): {n4_fail_fullU} fails for U=V\\Q, {n4_fail_inU} fails for U=N^-(Q)")
    print(f"   Sharp |B|=3 boundary: 6v source-free C_3^+ has B subseteq N^+(W) yet 0/{len(qks_h6)} B-avoiding QKs")
    print("\nALL EXACT-ARITHMETIC VERIFICATION SUITES PASSED!")


if __name__ == "__main__":
    main()
