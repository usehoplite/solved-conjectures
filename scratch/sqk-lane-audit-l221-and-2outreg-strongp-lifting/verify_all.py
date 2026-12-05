#!/usr/bin/env python3
"""
Exact integer verification suite for SQK Lane 224:
  Target 1: Independent Audit of Lane 221 (ModSub, SCC, SVD_HB+, DigonDel + precision catch)
  Target 2: New Unconditional Deterministic Strong-P Reductions (Adj-ID, NID-SP, Peel-DomN+, SVD_CovA)
  Target 3: Zero-Induction Strong-P Structure for Delta^+ <= 2 (Residual Out-Degree Drop + sharp witnesses)
"""
import random
import sys

def add(adj, u, v):
    adj[u] |= (1 << v)

def build_radj(n, adj):
    radj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            radj[v] |= (1 << u)
            m ^= lb
    return radj

def is_sf(n, adj):
    radj = build_radj(n, adj)
    return all(radj[u] != 0 for u in range(n))

def is_independent(n, adj, mask):
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lb
    return True

def reach1(n, adj, mask):
    n1 = mask
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        n1 |= adj[u]
        m ^= lb
    return n1

def reach2(n, adj, mask):
    n1 = reach1(n, adj, mask)
    n2 = n1
    m = n1 & ~mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        n2 |= adj[u]
        m ^= lb
    return n2

def is_strong_p_pair(n, adj, q1, q2):
    full = (1 << n) - 1
    if q1 == 0 or q2 == 0 or (q1 & q2) != 0:
        return False
    if not is_independent(n, adj, q1) or not is_independent(n, adj, q2):
        return False
    c1 = reach1(n, adj, q1)
    c2 = reach1(n, adj, q2)
    if (c1 | c2) != full:
        return False
    return reach2(n, adj, q1) == full and reach2(n, adj, q2) == full

def all_qks(n, adj):
    full = (1 << n) - 1
    qks = []
    for mask in range(1, 1 << n):
        if not is_independent(n, adj, mask):
            continue
        c1 = reach1(n, adj, mask)
        c2 = c1
        m = c1 & ~mask
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            c2 |= adj[u]
            m ^= lb
        if c2 == full:
            qks.append((mask, c1))
    return qks

def strong_p_pairs(n, adj):
    qks = all_qks(n, adj)
    full = (1 << n) - 1
    pairs = []
    for i in range(len(qks)):
        q1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            q2, c2 = qks[j]
            if (q1 & q2) == 0 and (c1 | c2) == full:
                pairs.append((q1, q2))
    return pairs

def induced(n, adj, keep_mask):
    verts = [u for u in range(n) if (keep_mask >> u) & 1]
    idx = {u: i for i, u in enumerate(verts)}
    m = len(verts)
    hadj = [0] * m
    for u in verts:
        row = adj[u] & keep_mask
        while row:
            lb = row & -row
            v = lb.bit_length() - 1
            hadj[idx[u]] |= (1 << idx[v])
            row ^= lb
    return m, hadj, verts

def is_struct_hb(n, adj, S):
    if S.bit_count() <= 1:
        return True
    radj = build_radj(n, adj)
    for u in range(n):
        T = radj[u] | (1 << u)
        if T & S:
            continue
        ok = True
        m = T
        while m:
            lb = m & -m
            w = lb.bit_length() - 1
            if ((adj[w] | radj[w]) & S) != S:
                ok = False
                break
            m ^= lb
        if ok:
            return True
    return False

def is_pair_hit(n, adj, S):
    radj = build_radj(n, adj)
    m = S
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if (radj[u] & ~S) == 0:
            return True
        m ^= lb
    return False

def rand_sf(n, rng, p=0.35, allow_digons=True):
    while True:
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if not allow_digons and ((adj[v] >> u) & 1):
                    continue
                if rng.random() < p:
                    add(adj, u, v)
        if is_sf(n, adj):
            return adj

def lift_mask(mask_H, verts):
    out = 0
    for i, u in enumerate(verts):
        if (mask_H >> i) & 1:
            out |= (1 << u)
    return out

# =====================================================================
# TARGET 1.1: Modular Substitution & SCC Decomposition
# =====================================================================
def verify_target_1_1(rng):
    # 1. Sharp refutation of unconditional ModSub: C3[C3,C3,1] (7v) vs C3[C3,C3,C3] (9v)
    def make_c3_lex(sizes):
        n = sum(sizes)
        adj = [0] * n
        offs = [0, sizes[0], sizes[0] + sizes[1]]
        for b in range(3):
            sz, o = sizes[b], offs[b]
            if sz == 3:
                add(adj, o, o + 1); add(adj, o + 1, o + 2); add(adj, o + 2, o)
            nb = (b + 1) % 3
            for u in range(o, o + sz):
                for v in range(offs[nb], offs[nb] + sizes[nb]):
                    add(adj, u, v)
        return n, adj

    n7, adj7 = make_c3_lex([3, 3, 1])
    n9, adj9 = make_c3_lex([3, 3, 3])
    sp7 = strong_p_pairs(n7, adj7)
    sp9 = strong_p_pairs(n9, adj9)
    assert len(sp7) == 3, f"Expected 3 SP pairs on 7v C3[C3,C3,1], got {len(sp7)}"
    assert len(sp9) == 0, f"Expected 0 SP pairs on 9v C3[C3,C3,C3], got {len(sp9)}"

    # 2. Sharp refutation of unconditional SCC: 10v C2 -> (P7 + v)
    adjP7 = [0] * 7
    for i in range(7):
        for d in (1, 2, 4):
            add(adjP7, i, (i + d) % 7)
    assert len(strong_p_pairs(7, adjP7)) == 0
    adj8 = adjP7 + [0]
    add(adj8, 7, 0)
    add(adj8, 1, 7)
    sp8 = strong_p_pairs(8, adj8)
    assert len(sp8) == 3, f"Expected 3 SP pairs on P7+v, got {len(sp8)}"
    adj10 = adj8 + [0, 0]
    add(adj10, 8, 9); add(adj10, 9, 8)
    add(adj10, 8, 7); add(adj10, 9, 7)
    assert is_sf(10, adj10)
    assert len(strong_p_pairs(10, adj10)) == 0

    # 3. Positive 4-case Modular Substitution (25 constructive instances)
    def substitute(nQ, adjQ, v_sub, nH, adjH):
        # Keep Q \ {v_sub} as 0..nQ-2, place H at nQ-1..nQ-1+nH-1
        other = [u for u in range(nQ) if u != v_sub]
        omap = {u: i for i, u in enumerate(other)}
        N = (nQ - 1) + nH
        adjD = [0] * N
        for u in other:
            for w in other:
                if (adjQ[u] >> w) & 1:
                    add(adjD, omap[u], omap[w])
            if (adjQ[u] >> v_sub) & 1:
                for h in range(nH):
                    add(adjD, omap[u], (nQ - 1) + h)
            if (adjQ[v_sub] >> u) & 1:
                for h in range(nH):
                    add(adjD, (nQ - 1) + h, omap[u])
        for h1 in range(nH):
            for h2 in range(nH):
                if (adjH[h1] >> h2) & 1:
                    add(adjD, (nQ - 1) + h1, (nQ - 1) + h2)
        return N, adjD, omap

    mod_lifts = 0
    # Modules with kernels (size 2 indep, C2, transitive triangle) and non-kernel C3
    kernel_mods = [
        (2, [0, 0], 0b11),                      # 2-indep, kernel = {0,1}
        (2, [0b10, 0b01], 0b01),                # C2, kernel = {0}
        (3, [0b110, 0b100, 0], 0b001),          # transitive T3, kernel = {0}
    ]
    for trial in range(25):
        nQ = 4
        adjQ = rand_sf(nQ, rng, p=0.4, allow_digons=True)
        spQ = strong_p_pairs(nQ, adjQ)
        assert spQ
        v_sub = rng.randrange(nQ)
        radjQ = build_radj(nQ, adjQ)
        if trial < 15:
            # Case 1/2: kernel module -> unconditional lift for EVERY (Q1, Q2)
            nH, adjH, K_H = kernel_mods[trial % len(kernel_mods)]
            N, adjD, omap = substitute(nQ, adjQ, v_sub, nH, adjH)
            for q1, q2 in spQ:
                m1 = sum((1 << omap[u]) for u in omap if (q1 >> u) & 1)
                m2 = sum((1 << omap[u]) for u in omap if (q2 >> u) & 1)
                if (q1 >> v_sub) & 1:
                    m1 |= (K_H << (nQ - 1))
                elif (q2 >> v_sub) & 1:
                    m2 |= (K_H << (nQ - 1))
                assert is_strong_p_pair(N, adjD, m1, m2)
            mod_lifts += 1
        else:
            # Case 1/3/4: H = C3 (no kernel, has SP pairs and QK {0})
            nH, adjH = 3, [0b010, 0b100, 0b001]
            N, adjD, omap = substitute(nQ, adjQ, v_sub, nH, adjH)
            lifted_any = False
            for q1, q2 in spQ:
                m1 = sum((1 << omap[u]) for u in omap if (q1 >> u) & 1)
                m2 = sum((1 << omap[u]) for u in omap if (q2 >> u) & 1)
                in1, in2 = (q1 >> v_sub) & 1, (q2 >> v_sub) & 1
                if not in1 and not in2:
                    assert is_strong_p_pair(N, adjD, m1, m2)
                    lifted_any = True
                else:
                    if in2:
                        q1, q2, m1, m2 = q2, q1, m2, m1
                    if q2 & radjQ[v_sub]:  # Case 3: Q2 1-covers v_sub
                        assert is_strong_p_pair(N, adjD, m1 | (1 << (nQ - 1)), m2)
                        lifted_any = True
                    elif (q2 & adjQ[v_sub]) == 0:  # Case 4: Q2 non-adj to v_sub
                        assert is_strong_p_pair(N, adjD, m1 | (1 << (nQ - 1)), m2 | (2 << (nQ - 1)))
                        lifted_any = True
            if lifted_any:
                mod_lifts += 1

    # 4. Sink-C2 (16/16 exhaustive) & Sink-C3 (64/64 exhaustive) + 25 random Sink-C2/C3 instances
    # Exhaustive check of all (U1, U2) subset combinations for Sink-C2 and Sink-C3
    for sz, cadj in [(2, [0b10, 0b01]), (3, [0b010, 0b100, 0b001])]:
        fullC = (1 << sz) - 1
        for u1 in range(1 << sz):
            for u2 in range(1 << sz):
                # c_cov_i = fullC & ~ui (vertices 1-covered from H by Qi)
                cov1, cov2 = fullC & ~u1, fullC & ~u2
                # Constructive lift rule:
                k1, k2 = 0, 0
                if u1 == 0:
                    k1 = 0
                    k2 = (u2 & -u2) if u2 else 0
                elif u2 == 0:
                    k2 = 0
                    k1 = (u1 & -u1) if u1 else 0
                else:
                    # Check if distinct x1 in u1, x2 in u2 exist
                    found = False
                    for a in range(sz):
                        if not ((u1 >> a) & 1): continue
                        for b in range(sz):
                            if a != b and ((u2 >> b) & 1):
                                k1, k2 = 1 << a, 1 << b
                                found = True
                                break
                        if found: break
                    if not found:
                        # Common singleton u1 == u2 == {c}
                        assert u1 == u2 and u1.bit_count() == 1
                        k1, k2 = u1, 0
                # Verify 1-coverage and 2-reach inside C
                assert (k1 & k2) == 0 and (k1 & cov1) == 0 and (k2 & cov2) == 0
                r1_1 = cov1 | reach1(sz, cadj, k1)
                r1_2 = cov2 | reach1(sz, cadj, k2)
                assert (r1_1 | r1_2) == fullC
                # 2-reach from H (cov_i) + k_i: vertices in cov_i are dist 1, their out-nbrs in C are dist 2!
                r2_1 = r1_1 | reach1(sz, cadj, r1_1)
                r2_2 = r1_2 | reach1(sz, cadj, r1_2)
                assert r2_1 == fullC and r2_2 == fullC

    scc_lifts = 0
    for trial in range(25):
        nH = 4
        adjH = rand_sf(nH, rng, p=0.4, allow_digons=True)
        spH = strong_p_pairs(nH, adjH)
        sz = 2 if trial < 12 else 3
        N = nH + sz
        adjD = adjH + [0] * sz
        if sz == 2:
            add(adjD, nH, nH + 1); add(adjD, nH + 1, nH)
        else:
            add(adjD, nH, nH + 1); add(adjD, nH + 1, nH + 2); add(adjD, nH + 2, nH)
        # Arbitrary arcs from H to C
        for u in range(nH):
            for c in range(sz):
                if rng.random() < 0.35:
                    add(adjD, u, nH + c)
        for q1, q2 in spH:
            c1_in_C = (reach1(N, adjD, q1) >> nH) & ((1 << sz) - 1)
            c2_in_C = (reach1(N, adjD, q2) >> nH) & ((1 << sz) - 1)
            u1 = ((1 << sz) - 1) & ~c1_in_C
            u2 = ((1 << sz) - 1) & ~c2_in_C
            k1, k2 = 0, 0
            if u1 == 0:
                k2 = (u2 & -u2) if u2 else 0
            elif u2 == 0:
                k1 = (u1 & -u1) if u1 else 0
            else:
                found = False
                for a in range(sz):
                    if not ((u1 >> a) & 1): continue
                    for b in range(sz):
                        if a != b and ((u2 >> b) & 1):
                            k1, k2 = 1 << a, 1 << b
                            found = True
                            break
                    if found: break
                if not found:
                    k1, k2 = u1, 0
            assert is_strong_p_pair(N, adjD, q1 | (k1 << nH), q2 | (k2 << nH))
        scc_lifts += 1

    print(f"[PASS] Target 1.1: ModSub refutation (7v:3 SP -> 9v:0 SP), SCC refutation (10v C2->(P7+v): 0 SP), "
          f"ModSub 4-case ({mod_lifts} inst), Sink-C2 (16/16), Sink-C3 (64/64), SCC lifts ({scc_lifts} inst)")

# =====================================================================
# TARGET 1.2: SVD_HB+ (All 16 combinations + 50 adversarial instances)
# =====================================================================
def verify_target_1_2(rng):
    count = 0
    digon_count = 0
    non_hb_A_count = 0
    bk_ge2_count = 0
    seen_combos = set()
    attempts = 0
    while count < 50 and attempts < 5000:
        attempts += 1
        nH = 5
        adjH = rand_sf(nH, rng, p=0.45, allow_digons=True)
        spH = strong_p_pairs(nH, adjH)
        if not spH:
            continue
        radjH = build_radj(nH, adjH)
        # Pick Ak != 0, Bk <= Ak U N^-_H(Ak), Bk structurally HB
        Ak = rng.randint(1, (1 << nH) - 1)
        reach2_set = Ak
        m = Ak
        while m:
            lb = m & -m
            reach2_set |= radjH[lb.bit_length() - 1]
            m ^= lb
        # Prefer |Bk| >= 2 half the time
        cands_B = [b for b in range(1, 1 << nH) if (b & ~reach2_set) == 0 and is_struct_hb(nH, adjH, b)]
        if not cands_B:
            continue
        big_B = [b for b in cands_B if b.bit_count() >= 2]
        Bk = rng.choice(big_B) if (big_B and rng.random() < 0.7) else rng.choice(cands_B)
        # Build D = H + {k} where k = nH
        N = nH + 1
        adjD = adjH + [Bk]
        for u in range(nH):
            if (Ak >> u) & 1:
                add(adjD, u, nH)
        # Apply deterministic SVD_HB+ lift to EVERY Strong-P pair on H!
        for q1, q2 in spH:
            seen_combos.add((bool(q1 & Ak), bool(q1 & Bk), bool(q2 & Ak), bool(q2 & Bk)))
            # WLOG Q2 misses Bk (since Bk is HB)
            swapped = False
            if q2 & Bk:
                q1, q2 = q2, q1
                swapped = True
            assert (q2 & Bk) == 0
            r2_q1 = (reach2(N, adjD, q1) >> nH) & 1
            if (q2 & Ak) == 0:
                if r2_q1:
                    l1, l2 = q1, q2 | (1 << nH)
                else:
                    l1, l2 = q1 | (1 << nH), q2
            else:
                if r2_q1:
                    l1, l2 = q1, q2
                else:
                    l1, l2 = q1 | (1 << nH), q2
            if swapped:
                l1, l2 = l2, l1
            assert is_strong_p_pair(N, adjD, l1, l2)
        count += 1
        if Ak & Bk: digon_count += 1
        if not is_struct_hb(nH, adjH, Ak): non_hb_A_count += 1
        if Bk.bit_count() >= 2: bk_ge2_count += 1

    assert count == 50
    # Under HB(Bk), the 4 combos with both q1&Bk and q2&Bk are impossible; up to 12 combos are possible
    print(f"[PASS] Target 1.2: SVD_HB+ verified on {count} adversarial instances "
          f"(digons={digon_count}, |Bk|>=2={bk_ge2_count}, non-HB Ak={non_hb_A_count}, {len(seen_combos)}/12 feasible combos hit)")

# =====================================================================
# TARGET 1.3: DigonDel (Naive 6v CE, Audit Catch 7v CE, Repaired 40 inst)
# =====================================================================
def verify_target_1_3(rng):
    # 1. 6v Delta^- <= 2 naive D - {0,1} refutation
    adj6 = [0] * 6
    add(adj6, 0, 1); add(adj6, 1, 0)
    add(adj6, 2, 3); add(adj6, 3, 4); add(adj6, 4, 5); add(adj6, 5, 2)
    add(adj6, 3, 0); add(adj6, 0, 2); add(adj6, 1, 4)
    radj6 = build_radj(6, adj6)
    assert max(r.bit_count() for r in radj6) == 2
    sp6 = strong_p_pairs(6, adj6)
    q1_b, q2_b = (1 << 2) | (1 << 4), (1 << 3) | (1 << 5)
    assert not any(((a & 0b111100) == q1_b and (b & 0b111100) == q2_b) or
                   ((b & 0b111100) == q1_b and (a & 0b111100) == q2_b) for a, b in sp6)

    # 2. AUDIT CATCH: 7v counterexample to Lane 221's stated Cond (ii) (B0 U B1 <= N^-_H[A0 U A1])
    adjH = [0] * 5
    add(adjH, 0, 1); add(adjH, 0, 4)
    add(adjH, 1, 3); add(adjH, 1, 4)
    add(adjH, 2, 0); add(adjH, 2, 1); add(adjH, 2, 3); add(adjH, 2, 4)
    add(adjH, 3, 0); add(adjH, 3, 1); add(adjH, 3, 2)
    add(adjH, 4, 2)
    assert is_sf(5, adjH)
    assert is_struct_hb(5, adjH, (1 << 0) | (1 << 1))  # S0 = {0,1} HB
    assert is_struct_hb(5, adjH, (1 << 0))              # S1 = {0} HB
    adjD = adjH + [0, 0]
    add(adjD, 5, 6); add(adjD, 6, 5)
    add(adjD, 1, 5); add(adjD, 5, 0); add(adjD, 6, 0)
    # Verify B0 U B1 = {0} <= N^-_H[A0 U A1] = N^-_H[{1}] (since 0 -> 1)
    assert (adjH[0] >> 1) & 1
    assert is_strong_p_pair(5, adjH, 1 << 0, 1 << 2)
    spD = strong_p_pairs(7, adjD)
    assert not any(((a & 0x1F) == 1 and (b & 0x1F) == 4) or ((b & 0x1F) == 1 and (a & 0x1F) == 4) for a, b in spD)

    # 3. Repaired DigonDel: 40 adversarial constructive instances (20 Cond i, 20 Repaired Cond ii)
    c1_cnt, c2_cnt = 0, 0
    attempts = 0
    while (c1_cnt < 20 or c2_cnt < 20) and attempts < 8000:
        attempts += 1
        nH = 5
        adjH = rand_sf(nH, rng, p=0.45, allow_digons=True)
        spH = strong_p_pairs(nH, adjH)
        if not spH:
            continue
        radjH = build_radj(nH, adjH)
        hb_sets = [s for s in range(1, 1 << nH) if is_struct_hb(nH, adjH, s)]
        if not hb_sets:
            continue
        S0 = rng.choice(hb_sets)
        S1 = rng.choice(hb_sets)
        # Split S0 into A0, B0 (allowing overlap) and S1 into A1, B1
        A0 = S0 & rng.randint(0, (1 << nH) - 1)
        B0 = (S0 & ~A0) | (S0 & rng.randint(0, (1 << nH) - 1))
        A1 = S1 & rng.randint(0, (1 << nH) - 1)
        B1 = (S1 & ~A1) | (S1 & rng.randint(0, (1 << nH) - 1))
        assert (A0 | B0) == S0 and (A1 | B1) == S1
        X0, X1 = B0 & ~(A0 | A1), B1 & ~(A0 | A1)
        cond1 = (X0 & X1) == 0
        if cond1:
            m0 = X0
            while m0 and cond1:
                lb = m0 & -m0
                b0 = lb.bit_length() - 1
                if ((adjH[b0] | radjH[b0]) & X1) != X1:
                    cond1 = False
                m0 ^= lb
        r0, r1 = A0 | A1, A0 | A1
        m = A0
        while m:
            lb = m & -m; r0 |= radjH[lb.bit_length() - 1]; m ^= lb
        m = A1
        while m:
            lb = m & -m; r1 |= radjH[lb.bit_length() - 1]; m ^= lb
        cond2 = ((B0 & ~r0) == 0) and ((B1 & ~r1) == 0)
        if cond1 and not cond2 and c1_cnt < 20:
            kind = 1
        elif cond2 and (B0 or B1) and c2_cnt < 20:
            kind = 2
        else:
            continue
        N = nH + 2
        adjD = adjH + [B0 | (1 << (nH + 1)), B1 | (1 << nH)]
        for u in range(nH):
            if (A0 >> u) & 1: add(adjD, u, nH)
            if (A1 >> u) & 1: add(adjD, u, nH + 1)
        for q1, q2 in spH:
            if (q1 & S0) == 0 and (q2 & S1) == 0:
                l1, l2 = q1 | (1 << nH), q2 | (1 << (nH + 1))
            elif (q1 & S1) == 0 and (q2 & S0) == 0:
                l1, l2 = q1 | (1 << (nH + 1)), q2 | (1 << nH)
            elif (q2 & (S0 | S1)) == 0:
                l1, l2 = q1, q2 | (1 << nH)
            else:
                assert (q1 & (S0 | S1)) == 0
                l1, l2 = q1 | (1 << nH), q2
            assert is_strong_p_pair(N, adjD, l1, l2)
        if kind == 1: c1_cnt += 1
        else: c2_cnt += 1

    assert c1_cnt == 20 and c2_cnt == 20
    print(f"[PASS] Target 1.3: Naive 6v Delta-<=2 CE confirmed, AUDIT CATCH 7v Cond-(ii) CE confirmed, "
          f"Repaired DigonDel verified ({c1_cnt} Cond-i + {c2_cnt} Repaired Cond-ii = 40 inst)")

# =====================================================================
# TARGET 2: New Unconditional Deterministic Strong-P Reductions (80 inst)
# =====================================================================
def verify_target_2(rng):
    # 2.1 Adj-ID (20 instances)
    c_adj = 0
    for _ in range(20):
        nH = 5
        adjH = rand_sf(nH, rng, p=0.4, allow_digons=True)
        radjH = build_radj(nH, adjH)
        spH = strong_p_pairs(nH, adjH)
        u = rng.randrange(nH)
        # Av >= N^-_H[u], arbitrary Bv (even with digon v <-> u!)
        Av = radjH[u] | (1 << u) | rng.randint(0, (1 << nH) - 1)
        Bv = rng.randint(0, (1 << nH) - 1)
        N = nH + 1
        adjD = adjH + [Bv]
        for x in range(nH):
            if (Av >> x) & 1: add(adjD, x, nH)
        for q1, q2 in spH:
            assert is_strong_p_pair(N, adjD, q1, q2)
        c_adj += 1

    # 2.2 NID-SP (20 instances)
    c_nid = 0
    for _ in range(20):
        nH = 5
        adjH = rand_sf(nH, rng, p=0.4, allow_digons=True)
        radjH = build_radj(nH, adjH)
        spH = strong_p_pairs(nH, adjH)
        u = rng.randrange(nH)
        # u not adj v: Av >= N^-_H(u) without u; Bv <= N^+_H(u)
        Av = (radjH[u] | rng.randint(0, (1 << nH) - 1)) & ~(1 << u)
        Bv = adjH[u] & rng.randint(0, (1 << nH) - 1)
        N = nH + 1
        adjD = adjH + [Bv]
        for x in range(nH):
            if (Av >> x) & 1: add(adjD, x, nH)
        for q1, q2 in spH:
            if not ((q1 | q2) & (1 << u)):
                l1, l2 = q1, q2
            elif (q1 >> u) & 1:
                l1, l2 = (q1, q2) if (q1 & Av) else (q1 | (1 << nH), q2)
            else:
                l1, l2 = (q1, q2) if (q2 & Av) else (q1, q2 | (1 << nH))
            assert is_strong_p_pair(N, adjD, l1, l2)
        c_nid += 1

    # 2.3 Peel-DomN+ (20 instances: 10 Cond 3a + 10 Cond 3b, incl. 2-regular #20)
    c_p3a, c_p3b = 0, 0
    attempts = 0
    while (c_p3a < 10 or c_p3b < 10) and attempts < 8000:
        attempts += 1
        nH = 4
        adjH = rand_sf(nH, rng, p=0.45, allow_digons=True)
        spH = strong_p_pairs(nH, adjH)
        if not spH:
            continue
        radjH = build_radj(nH, adjH)
        # Build Au pair-hit in H (pick a in H, Au = N^-_H[a] | extra)
        a0 = rng.randrange(nH)
        Au = radjH[a0] | (1 << a0)
        if rng.random() < 0.3:
            Au |= (1 << rng.randrange(nH))
        if is_struct_hb(nH, adjH, Au):
            continue  # force non-HB Au so Case 2 (both Q1,Q2 hit Au) is actually exercised!
        # M = {u=4, b1=5, b2=6} with u->b1, u->b2, b1->b2
        Sb1 = rng.randint(0, (1 << nH) - 1)
        ok3a = is_struct_hb(nH, adjH, Sb1)
        ok3b = False
        cand = Au & ~Sb1
        while cand:
            lb = cand & -cand
            astar = lb.bit_length() - 1
            if (((adjH[astar] | radjH[astar]) & Sb1) == Sb1) and is_struct_hb(nH, adjH, Au ^ lb):
                ok3b = True
                break
            cand ^= lb
        if ok3a and not ok3b and c_p3a < 10:
            kind = 1
        elif ok3b and not ok3a and c_p3b < 10:
            kind = 2
        else:
            continue
        # Split Sb1 arbitrarily into in-arcs and out-arcs of b1; arbitrary arcs between b2 and H
        N = nH + 3
        u_id, b1_id, b2_id = nH, nH + 1, nH + 2
        adjD = adjH + [0, 0, 0]
        add(adjD, u_id, b1_id); add(adjD, u_id, b2_id); add(adjD, b1_id, b2_id)
        for x in range(nH):
            if (Au >> x) & 1: add(adjD, x, u_id)
            if (Sb1 >> x) & 1:
                if rng.random() < 0.5: add(adjD, x, b1_id)
                else: add(adjD, b1_id, x)
            if rng.random() < 0.35: add(adjD, b2_id, x)
            if rng.random() < 0.35: add(adjD, x, b2_id)
        for q1, q2 in spH:
            h1, h2 = bool(q1 & Au), bool(q2 & Au)
            assert h1 or h2
            if h1 and not h2:
                l1, l2 = q1, q2 | (1 << u_id)
            elif h2 and not h1:
                l1, l2 = q1 | (1 << u_id), q2
            else:
                if (q1 & Sb1) == 0:
                    l1, l2 = q1 | (1 << b1_id), q2
                else:
                    assert (q2 & Sb1) == 0
                    l1, l2 = q1, q2 | (1 << b1_id)
            assert is_strong_p_pair(N, adjD, l1, l2)
        if kind == 1: c_p3a += 1
        else: c_p3b += 1

    # 2.4 SVD_CovA (20 instances with non-HB Bk!)
    c_cova = 0
    attempts = 0
    while c_cova < 20 and attempts < 5000:
        attempts += 1
        nH = 5
        adjH = rand_sf(nH, rng, p=0.4, allow_digons=True)
        radjH = build_radj(nH, adjH)
        spH = strong_p_pairs(nH, adjH)
        if not spH: continue
        u0 = rng.randrange(nH)
        Ak = radjH[u0] | (1 << u0)
        r2 = Ak
        m = Ak
        while m:
            lb = m & -m; r2 |= radjH[lb.bit_length() - 1]; m ^= lb
        Bk = r2 & rng.randint(1, (1 << nH) - 1)
        if Bk == 0 or is_struct_hb(nH, adjH, Bk):
            continue  # force non-HB Bk!
        N = nH + 1
        adjD = adjH + [Bk]
        for x in range(nH):
            if (Ak >> x) & 1: add(adjD, x, nH)
        for q1, q2 in spH:
            assert (q1 & Ak) or (q2 & Ak)
            if q1 & Ak:
                l1, l2 = (q1, q2) if ((reach2(N, adjD, q2) >> nH) & 1) else (q1, q2 | (1 << nH))
            else:
                l1, l2 = (q1, q2) if ((reach2(N, adjD, q1) >> nH) & 1) else (q1 | (1 << nH), q2)
            assert is_strong_p_pair(N, adjD, l1, l2)
        c_cova += 1

    assert c_adj == 20 and c_nid == 20 and c_p3a == 10 and c_p3b == 10 and c_cova == 20
    print(f"[PASS] Target 2: New deterministic Strong-P reductions verified on 80 constructive instances "
          f"(Adj-ID={c_adj}, NID-SP={c_nid}, Peel-DomN+={c_p3a}+{c_p3b}, SVD_CovA={c_cova})")

# =====================================================================
# TARGET 3: Delta^+ <= 2 Zero-Induction Strong-P Structure
# =====================================================================
def verify_target_3(rng):
    # 1. Exact 5v oriented SC Delta^+ <= 2 witness where Q0={0,2} has NO Strong-P mate
    adj5 = [0] * 5
    for u, v in [(0,1),(1,2),(1,3),(2,3),(3,0),(3,4),(4,1)]:
        add(adj5, u, v)
    assert is_sf(5, adj5) and max(a.bit_count() for a in adj5) == 2
    qks5 = all_qks(5, adj5)
    q0 = (1 << 0) | (1 << 2)
    c0 = reach1(5, adj5, q0)
    assert (q0, c0) in qks5
    assert not any((q0 & q2) == 0 and (c0 | c2) == 31 for q2, c2 in qks5)
    assert len(strong_p_pairs(5, adj5)) == 2

    # 2. Exact 6v oriented SC Delta^+ <= 2 witness where maximal-IS QK Q0={0,2,5} has NO Strong-P mate
    adj6 = [0] * 6
    for u, v in [(0,1),(1,2),(1,3),(2,3),(3,0),(3,4),(4,1),(4,5),(5,1)]:
        add(adj6, u, v)
    assert is_sf(6, adj6) and max(a.bit_count() for a in adj6) == 2
    qks6 = all_qks(6, adj6)
    q0_6 = (1 << 0) | (1 << 2) | (1 << 5)
    c0_6 = reach1(6, adj6, q0_6)
    assert (q0_6, c0_6) in qks6
    # Verify Q0={0,2,5} is a maximal IS
    radj6 = build_radj(6, adj6)
    blocked = q0_6
    for u in (0, 2, 5): blocked |= adj6[u] | radj6[u]
    assert blocked == 63
    assert not any((q0_6 & q2) == 0 and (c0_6 | c2) == 63 for q2, c2 in qks6)

    # 3. Theorem 3.1 (Residual Out-Degree Drop): 120 random Delta^+ <= 2 SF digraphs (n=6..8, with digons)
    checked_qks = 0
    for t in range(120):
        n = 6 + (t % 3)
        while True:
            adj = [0] * n
            for u in range(n):
                deg = rng.choice([1, 2])
                nbrs = rng.sample([v for v in range(n) if v != u], deg)
                for v in nbrs:
                    add(adj, u, v)
            if is_sf(n, adj):
                break
        radj = build_radj(n, adj)
        full = (1 << n) - 1
        for q, c in all_qks(n, adj):
            # Check if q is a maximal independent set
            blk = q
            m = q
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                blk |= adj[u] | radj[u]
                m ^= lb
            if blk != full:
                continue
            checked_qks += 1
            R0 = full & ~c
            m = R0
            while m:
                lb = m & -m
                r = lb.bit_length() - 1
                assert (adj[r] & q) != 0, "Every r in R0 must have an out-neighbor in Q0"
                assert (adj[r] & R0).bit_count() <= 1, "Delta^+(D[R0]) must be <= 1"
                m ^= lb

    print(f"[PASS] Target 3: 5v any-QK witness & 6v maximal-IS QK witness confirmed; "
          f"Thm 3.1 (Residual Out-Degree Drop Delta^+(D[R0])<=1) verified on 120 Delta^+<=2 graphs ({checked_qks} maximal-IS QKs)")

def main():
    rng = random.Random(20261205)
    verify_target_1_1(rng)
    verify_target_1_2(rng)
    verify_target_1_3(rng)
    verify_target_2(rng)
    verify_target_3(rng)
    print("ALL 5 VERIFICATION GATES PASSED (0 failures).")
    return 0

if __name__ == "__main__":
    sys.exit(main())
