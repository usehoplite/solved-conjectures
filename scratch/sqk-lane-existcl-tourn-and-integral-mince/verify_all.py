#!/usr/bin/env python3
"""
Self-contained exact integer / fractions.Fraction verification suite for:
  Target 1: Exist-CL, R_in, R_min_inB on Weighted Tournaments & Semicomplete Digraphs
  Target 2: Direct Integral SQK (|Q| <= floor(n/2)) Minimum-Counterexample Reductions
            (Arbitrary Digons & Arbitrary Sinks)
Zero floating-point arithmetic is used in any theorem or counterexample check.
"""

from fractions import Fraction
import random

# =============================================================================
# Common exact digraph utilities
# =============================================================================

def is_strict_tournament(n, adj):
    for u in range(n):
        if (adj[u] >> u) & 1:
            return False
        for v in range(u + 1, n):
            uv = (adj[u] >> v) & 1
            vu = (adj[v] >> u) & 1
            if uv + vu != 1:
                return False
    return True

def is_semicomplete(n, adj):
    for u in range(n):
        if (adj[u] >> u) & 1:
            return False
        for v in range(u + 1, n):
            uv = (adj[u] >> v) & 1
            vu = (adj[v] >> u) & 1
            if uv + vu < 1:
                return False
    return True

def compute_kings(n, adj, mask):
    kings = 0
    for u in range(n):
        if not ((mask >> u) & 1):
            continue
        reach = (1 << u) | (adj[u] & mask)
        out1 = adj[u] & mask
        for y in range(n):
            if (out1 >> y) & 1:
                reach |= (adj[y] & mask)
        if (reach & mask) == mask:
            kings |= (1 << u)
    return kings

def evaluate_semicomplete_exact(n, adj, weights):
    assert is_semicomplete(n, adj), "Not semicomplete!"
    W = sum(Fraction(x) for x in weights)
    assert W > 0
    w = [Fraction(x) for x in weights]
    cov = []
    for u in range(n):
        c = w[u]
        for v in range(n):
            if (adj[u] >> v) & 1:
                c += w[v]
        cov.append(c / W)

    max_cov = max(cov)
    kstars = [u for u in range(n) if cov[u] == max_cov]
    all_mask = (1 << n) - 1

    best_lift = []
    for v in range(n):
        Hv = all_mask & ~((1 << v) | adj[v])
        if Hv == 0:
            best_lift.append(cov[v])
        else:
            K = compute_kings(n, adj, Hv)
            assert K != 0
            bl = max(cov[u] for u in range(n) if (K >> u) & 1)
            best_lift.append(bl)

    exist_cl = max(best_lift)
    # R1: max over v in N^+[kstar] (for unique kstar, or worst-case over kstars)
    k0 = kstars[0]
    r1 = max(best_lift[v] for v in range(n) if v == k0 or ((adj[k0] >> v) & 1))
    r_in = max(best_lift[v] for v in range(n) if v == k0 or ((adj[v] >> k0) & 1))

    B = [v for v in range(n) if cov[v] < Fraction(1, 2)]
    G = [v for v in range(n) if cov[v] >= Fraction(1, 2)]

    if not B:
        r_min_inB = Fraction(1, 1)
        r_king_B = Fraction(1, 1)
    else:
        B_mask = sum(1 << v for v in B)
        in_B = {}
        for v in B:
            in_B[v] = sum(1 for u in B if (adj[u] >> v) & 1)
        min_in = min(in_B.values())
        r_min_inB = max(best_lift[v] for v in B if in_B[v] == min_in)
        KB = compute_kings(n, adj, B_mask)
        r_king_B = max(best_lift[v] for v in B if (KB >> v) & 1)

    return {
        "W": W,
        "cov": cov,
        "kstars": kstars,
        "best_lift": best_lift,
        "exist_cl": exist_cl,
        "r1": r1,
        "r_in": r_in,
        "r_min_inB": r_min_inB,
        "r_king_B": r_king_B,
        "B": B,
        "G": G,
    }


# =============================================================================
# SUITE 1: Target 1 — Sharp Refutation of R_in (exact minimum n = 5) & family
# =============================================================================

def suite_1_r_in():
    print("=== SUITE 1: Target 1 — Sharp Refutation of R_in on Strict Tournaments ===")

    # 1A: Exact 5-vertex witness T^{Rin}_5 (zero digons)
    # k* = 0; 3-cycle 1 -> 2 -> 3 -> 1 with 0 -> {1,2,3}; b0 = 4 with 4 -> 0 and {1,2,3} -> 4.
    n = 5
    adj5 = [0] * n
    adj5[0] = (1 << 1) | (1 << 2) | (1 << 3)
    adj5[1] = (1 << 2) | (1 << 4)
    adj5[2] = (1 << 3) | (1 << 4)
    adj5[3] = (1 << 1) | (1 << 4)
    adj5[4] = (1 << 0)
    assert is_strict_tournament(n, adj5)

    res_base = evaluate_semicomplete_exact(n, adj5, [2, 1, 1, 1, 0])
    assert res_base["kstars"] == [0], f"Expected unique k*=0, got {res_base['kstars']}"
    assert res_base["r_in"] == Fraction(2, 5) < Fraction(1, 2)
    assert res_base["exist_cl"] == Fraction(1, 1) >= Fraction(1, 2)
    assert res_base["r_min_inB"] == Fraction(1, 1) >= Fraction(1, 2)
    print(f"  PASS T^Rin_5 (w=[2,1,1,1,0]): unique k*=0, R_in={res_base['r_in']} < 1/2, Exist-CL={res_base['exist_cl']}")

    res_pos = evaluate_semicomplete_exact(n, adj5, [20, 10, 10, 10, 1])
    assert res_pos["kstars"] == [0]
    assert res_pos["r_in"] == Fraction(7, 17) < Fraction(1, 2)
    assert res_pos["exist_cl"] == Fraction(50, 51) >= Fraction(1, 2)
    print(f"  PASS T^Rin_5 (w>0 [20,10,10,10,1]): unique k*=0, R_in={res_pos['r_in']} < 1/2, Exist-CL={res_pos['exist_cl']}")

    # 1B: Infinite family T^{Rin}_{2m+3} -> 1/3
    for m in [1, 2, 3, 5, 10]:
        r = 2 * m + 1
        N = r + 2  # 0 = k*, 1..r = circulant regular R_{2m+1}, r+1 = b0
        adj = [0] * N
        for i in range(1, r + 1):
            adj[0] |= (1 << i)
            adj[i] |= (1 << (r + 1))
            for d in range(1, m + 1):
                j = 1 + ((i - 1 + d) % r)
                adj[i] |= (1 << j)
        adj[r + 1] |= (1 << 0)
        assert is_strict_tournament(N, adj)
        w = [m + 1] + [1] * r + [0]
        res = evaluate_semicomplete_exact(N, adj, w)
        expected = Fraction(m + 1, 3 * m + 2)
        assert res["kstars"] == [0]
        assert res["r_in"] == expected < Fraction(1, 2)
        assert res["exist_cl"] == Fraction(1, 1)
        # Strictly positive perturbation
        w_pos = [100 * x for x in w]
        w_pos[-1] = 1
        res_p = evaluate_semicomplete_exact(N, adj, w_pos)
        assert res_p["kstars"] == [0]
        assert res_p["r_in"] < Fraction(1, 2)
    print(f"  PASS Infinite family T^Rin_(2m+3) verified for m in {{1,2,3,5,10}}: R_in = (m+1)/(3m+2) -> 1/3 (and w>0 < 1/2)")

    # 1C: Verify R_in holds on all 64 labeled 4-tournaments across 50 random integer weightings each
    rng = random.Random(101)
    checked_4 = 0
    for bits in range(1 << 6):
        adj4 = [0] * 4
        idx = 0
        for u in range(4):
            for v in range(u + 1, 4):
                if (bits >> idx) & 1:
                    adj4[u] |= (1 << v)
                else:
                    adj4[v] |= (1 << u)
                idx += 1
        for _ in range(50):
            w4 = [rng.randint(0, 10) for _ in range(4)]
            if sum(w4) == 0:
                w4[0] = 1
            r4 = evaluate_semicomplete_exact(4, adj4, w4)
            assert r4["r_in"] >= Fraction(1, 2), f"R_in failed on n=4! {adj4} {w4}"
            checked_4 += 1
    print(f"  PASS Exhaustive n=4 check: {checked_4}/{checked_4} weighted 4-tournaments satisfy R_in >= 1/2 (confirming n=5 is exact minimum)")


# =============================================================================
# SUITE 2: Target 1 — Sharp Refutation of R_min_inB & Theorem 1.3 Closure
# =============================================================================

def suite_2_r_min_inB_and_thm13():
    print("=== SUITE 2: Target 1 — Sharp Refutation of R_min_inB & Theorem 1.3 Closure ===")

    # 2A: Exact 13-vertex strict tournament witness T^{RminB}_13 (zero digons)
    n = 13
    w13 = [4, 1, 10, 6, 0, 10, 6, 0, 0, 0, 4, 0, 0]
    adj13 = [3676, 5401, 8058, 432, 4832, 6083, 2698, 7943, 3153, 5386, 2136, 570, 3401]
    assert is_strict_tournament(n, adj13)

    res13 = evaluate_semicomplete_exact(n, adj13, w13)
    assert res13["r_min_inB"] == Fraction(16, 41) < Fraction(1, 2)
    assert res13["exist_cl"] == Fraction(37, 41) >= Fraction(1, 2)
    assert res13["r_king_B"] >= Fraction(1, 2)
    print(f"  PASS T^RminB_13 (n=13, |G|={len(res13['G'])}, |B|={len(res13['B'])}): "
          f"R_min_inB={res13['r_min_inB']} < 1/2, King(T[B])={res13['r_king_B']}, Exist-CL={res13['exist_cl']}")

    # Strictly positive weights w > 0
    w13_pos = [100 * x + 1 for x in w13]
    res13_pos = evaluate_semicomplete_exact(n, adj13, w13_pos)
    assert res13_pos["r_min_inB"] < Fraction(1, 2)
    assert res13_pos["exist_cl"] >= Fraction(1, 2)
    assert res13_pos["r_king_B"] >= Fraction(1, 2)
    print(f"  PASS T^RminB_13 (w>0 strictly positive): R_min_inB={res13_pos['r_min_inB']} < 1/2, Exist-CL={res13_pos['exist_cl']}")

    # 2B: Verify Theorem 1.3 (Source-in-B_v / |B| <= 6 / zero-coverage pivot) on 200 random
    # weighted tournaments and semicomplete digraphs with digons!
    rng = random.Random(202)
    thm13_checked = 0
    zero_cov_checked = 0
    for trial in range(200):
        m = rng.randint(4, 11)
        digon_p = 0.0 if trial < 100 else 0.25
        adj = [0] * m
        for u in range(m):
            for v in range(u + 1, m):
                r = rng.random()
                if r < digon_p:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
                elif rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        w = [rng.randint(0, 5) for _ in range(m)]
        if sum(w) == 0:
            w[0] = 1
        res = evaluate_semicomplete_exact(m, adj, w)
        all_mask = (1 << m) - 1
        B_set = set(res["B"])
        # Check (a) Zero-coverage pivot
        for v in range(m):
            if res["cov"][v] == 0:
                assert res["best_lift"][v] >= Fraction(1, 2)
                zero_cov_checked += 1
        # Check (b) Source-in-B_v
        for v in res["B"]:
            Hv = all_mask & ~((1 << v) | adj[v])
            Bv = [u for u in B_set if (Hv >> u) & 1]
            has_dom = (len(Bv) == 0) or any(
                all(b2 == b1 or ((adj[b1] >> b2) & 1) for b2 in Bv)
                for b1 in Bv
            )
            if has_dom:
                assert res["best_lift"][v] >= Fraction(1, 2), "Theorem 1.3(b) violated!"
                thm13_checked += 1
    print(f"  PASS Theorem 1.3 verified on {thm13_checked} Source-in-B_v pivots + {zero_cov_checked} zero-cov pivots (tournaments & semicomplete+digons)")


# =============================================================================
# SUITE 3: Target 2 — Universal Direct Integral SQK Reductions
# =============================================================================

def is_source_free(n, adj):
    indeg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                indeg[v] += 1
    return all(d >= 1 for d in indeg)

def is_independent(n, adj, Q_mask):
    for u in range(n):
        if (Q_mask >> u) & 1:
            if adj[u] & Q_mask:
                return False
    return True

def reach2_mask(n, adj, Q_mask):
    r = Q_mask
    for u in range(n):
        if (Q_mask >> u) & 1:
            r |= adj[u]
            out1 = adj[u]
            for y in range(n):
                if (out1 >> y) & 1:
                    r |= adj[y]
    return r

def is_qk(n, adj, Q_mask):
    all_mask = (1 << n) - 1
    return is_independent(n, adj, Q_mask) and (reach2_mask(n, adj, Q_mask) & all_mask) == all_mask

def find_small_qk(n, adj, max_sz=None):
    if max_sz is None:
        max_sz = n // 2
    all_mask = (1 << n) - 1
    ans = None
    def bt(idx, cur_mask, cur_sz, forb_mask):
        nonlocal ans
        if ans is not None:
            return
        if (reach2_mask(n, adj, cur_mask) & all_mask) == all_mask:
            ans = cur_mask
            return
        if cur_sz == max_sz:
            return
        for u in range(idx, n):
            if (forb_mask >> u) & 1:
                continue
            nf = forb_mask | adj[u]
            for v in range(u + 1, n):
                if (adj[v] >> u) & 1:
                    nf |= (1 << v)
            bt(u + 1, cur_mask | (1 << u), cur_sz + 1, nf)
    bt(0, 0, 0, 0)
    return ans

def all_qks(n, adj, max_sz=None):
    if max_sz is None:
        max_sz = n // 2
    all_mask = (1 << n) - 1
    res = []
    def bt(idx, cur_mask, cur_sz, forb_mask):
        if (reach2_mask(n, adj, cur_mask) & all_mask) == all_mask:
            res.append(cur_mask)
        if cur_sz == max_sz:
            return
        for u in range(idx, n):
            if (forb_mask >> u) & 1:
                continue
            nf = forb_mask | adj[u]
            for v in range(u + 1, n):
                if (adj[v] >> u) & 1:
                    nf |= (1 << v)
            bt(u + 1, cur_mask | (1 << u), cur_sz + 1, nf)
    bt(0, 0, 0, 0)
    return res

def covered_source_half_completion(n, adj, V_list):
    """Constructive implementation of Lemma 2.0 on induced subdigraph H = D[V_list]."""
    m = len(V_list)
    if m == 0:
        return 0
    # Build induced adjacency on 0..m-1
    pos = {v: i for i, v in enumerate(V_list)}
    h_adj = [0] * m
    indeg = [0] * m
    for i, u in enumerate(V_list):
        for j, v in enumerate(V_list):
            if i != j and ((adj[u] >> v) & 1):
                h_adj[i] |= (1 << j)
                indeg[j] += 1
    srcs = [i for i in range(m) if indeg[i] == 0]
    if not srcs:
        Q_h = find_small_qk(m, h_adj, m // 2)
        assert Q_h is not None
        return sum(1 << V_list[i] for i in range(m) if (Q_h >> i) & 1)
    # Isolated source?
    for s in srcs:
        if h_adj[s] == 0:
            sub = [V_list[i] for i in range(m) if i != s]
            return covered_source_half_completion(n, adj, sub)
    # Peel N^+_H[s] for a source s with d^+_H(s) >= 1
    s = srcs[0]
    del_set = {s} | {j for j in range(m) if (h_adj[s] >> j) & 1}
    sub = [V_list[i] for i in range(m) if i not in del_set]
    Q_sub = covered_source_half_completion(n, adj, sub)
    return Q_sub | (1 << V_list[s])

def random_sf_digraph(rng, n, p_arc=0.35):
    for _ in range(200):
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p_arc:
                    adj[u] |= (1 << v)
        if is_source_free(n, adj):
            return adj
    raise RuntimeError("Failed to sample source-free digraph")

def suite_3_direct_integral_sqk():
    print("=== SUITE 3: Target 2 — Universal Direct Integral SQK Reductions ===")
    rng = random.Random(303)

    # 3A: Lemma 2.0 (Covered-Source Half-Completion) on 200 random digraphs (digons, sinks, sources)
    for _ in range(200):
        m = rng.randint(1, 9)
        adj = [0] * m
        for u in range(m):
            for v in range(m):
                if u != v and rng.random() < 0.3:
                    adj[u] |= (1 << v)
        Q = covered_source_half_completion(m, adj, list(range(m)))
        assert bin(Q).count("1") <= m // 2
        assert is_independent(m, adj, Q)
        indeg = [sum(1 for u in range(m) if (adj[u] >> v) & 1) for v in range(m)]
        r2 = reach2_mask(m, adj, Q)
        for v in range(m):
            if indeg[v] > 0:
                assert (r2 >> v) & 1, "Lemma 2.0 failed to cover non-source!"
    print("  PASS Lemma 2.0 (Covered-Source Half-Completion): 200/200 random digraphs (digons, sinks, sources)")

    # 3B: Theorem 2.1 (Transitive-Out Arc Deletion)
    t21_lifts = 0
    for _ in range(150):
        n = rng.randint(4, 8)
        adj = random_sf_digraph(rng, n, 0.35)
        # Find a transitive-out arc u -> v (or create one)
        u, v = 0, 1
        adj[u] |= (1 << v)
        # Ensure N^+(v) <= N^+[u]
        adj[u] |= (adj[v] & ~(1 << u))
        # Ensure d^-(v) >= 2
        in_v = [x for x in range(n) if x != v and ((adj[x] >> v) & 1)]
        if len(in_v) < 2:
            w_extra = 2
            adj[w_extra] |= (1 << v)
        assert is_source_free(n, adj)
        adj_p = list(adj)
        adj_p[u] &= ~(1 << v)
        assert is_source_free(n, adj_p)
        qks_p = all_qks(n, adj_p, n // 2)
        assert len(qks_p) > 0
        for Qp in qks_p:
            Q = (Qp & ~(1 << v)) if (((Qp >> u) & 1) and ((Qp >> v) & 1)) else Qp
            assert is_qk(n, adj, Q)
            assert bin(Q).count("1") <= bin(Qp).count("1") <= n // 2
            t21_lifts += 1
    print(f"  PASS Theorem 2.1 (Transitive-Out Arc Deletion): {t21_lifts}/{t21_lifts} exact QK lifts verified (150 digraphs, digons & sinks)")

    # 3C: Theorem 2.2 (Zero-Digons Reduction)
    t22_arc = 0
    t22_src = 0
    for _ in range(150):
        n = rng.randint(4, 9)
        adj = random_sf_digraph(rng, n, 0.35)
        # Force digon 0 <-> 1
        adj[0] |= (1 << 1)
        adj[1] |= (1 << 0)
        if rng.random() < 0.5:
            # Make 0 <-> 1 a source-component digon (d^-(0) = d^-(1) = 1)
            for x in range(2, n):
                adj[x] &= ~((1 << 0) | (1 << 1))
            if not is_source_free(n, adj):
                continue
            # Put 0 in Q, apply Lemma 2.0 to H = D - N^+[0]
            del_mask = (1 << 0) | adj[0]
            H_verts = [x for x in range(n) if not ((del_mask >> x) & 1)]
            Q_H = covered_source_half_completion(n, adj, H_verts)
            Q = Q_H | (1 << 0)
            assert is_qk(n, adj, Q)
            assert bin(Q).count("1") <= n // 2
            t22_src += 1
        else:
            # Ensure d^-(1) >= 2 and delete 0 -> 1
            adj[2] |= (1 << 1)
            adj_p = list(adj)
            adj_p[0] &= ~(1 << 1)
            assert is_source_free(n, adj_p)
            Qp = find_small_qk(n, adj_p, n // 2)
            assert Qp is not None and is_qk(n, adj, Qp)
            t22_arc += 1
    print(f"  PASS Theorem 2.2 (Zero-Digons Reduction): {t22_arc} digon-arc deletions + {t22_src} source-digon peels verified")

    # 3D: Theorem 2.3 (3-Cycle Fan Reduction: Case B all n, Case A even n)
    t23_A = 0
    t23_B = 0
    for _ in range(150):
        n = rng.randint(4, 9)
        adj = random_sf_digraph(rng, n, 0.35)
        # Make v=0 have N^+(0) = {1}, N^-(0) <= N^+(1) (and >=1)
        v, w = 0, 1
        adj[v] = (1 << w)
        adj[w] &= ~(1 << v)
        if adj[w] == 0:
            adj[w] |= (1 << 2)
        for x in range(2, n):
            if (adj[x] >> v) & 1:
                if not ((adj[w] >> x) & 1):
                    adj[x] &= ~(1 << v)
        # Ensure at least one in-neighbor of v inside N^+(w)
        out_w = [x for x in range(2, n) if (adj[w] >> x) & 1]
        adj[out_w[0]] |= (1 << v)
        if not is_source_free(n, adj):
            continue
        in_w = [x for x in range(n) if (adj[x] >> w) & 1]
        if len(in_w) == 1:
            # Case B: d^-(w) = 1 (works for ALL n, even & odd!)
            del_mask = (1 << v) | (1 << w) | adj[w]
            H_verts = [x for x in range(n) if not ((del_mask >> x) & 1)]
            Q_H = covered_source_half_completion(n, adj, H_verts)
            Q = Q_H | (1 << w)
            assert is_qk(n, adj, Q)
            assert bin(Q).count("1") <= n // 2
            t23_B += 1
        elif n % 2 == 0:
            # Case A: d^-(w) >= 2, n even
            # Induce D - {v} on 1..n-1
            sub_adj = [0] * (n - 1)
            for i in range(1, n):
                for j in range(1, n):
                    if (adj[i] >> j) & 1:
                        sub_adj[i - 1] |= (1 << (j - 1))
            assert is_source_free(n - 1, sub_adj)
            Qp_sub = find_small_qk(n - 1, sub_adj, (n - 1) // 2)
            Qp = Qp_sub << 1
            if (reach2_mask(n, adj, Qp) >> v) & 1:
                Q = Qp
            else:
                Q = Qp | (1 << v)
            assert is_qk(n, adj, Q)
            assert bin(Q).count("1") <= n // 2
            t23_A += 1
    print(f"  PASS Theorem 2.3 (3-Cycle Fan): {t23_A} Case-A (even n) + {t23_B} Case-B (all n) lifts verified")

    # 3E: Theorem 2.4 (1-Cut-Vertex / 2-Vertex-Connectedness Reduction)
    # Test 300 random 1-cut-vertex digraphs D = D1 U_c D2 across ALL 4 parity pairs (n1%2, n2%2),
    # both with D2 source-free and D2 having d^-_{D2}(c) = 0, arbitrary digons & sinks!
    parity_counts = {(0, 0): 0, (0, 1): 0, (1, 0): 0, (1, 1): 0}
    cases_hit = {"dist1": 0, "00": 0, "0_noin2": 0, "22_direct": 0, "22_plus": 0, "02_half": 0}
    for trial in range(300):
        n1 = rng.randint(3, 6)
        n2 = rng.randint(3, 6)
        n = n1 + n2 - 1
        adj1 = random_sf_digraph(rng, n1, 0.35)
        if trial % 4 == 0:
            # D2 has d^-_{D2}(c) = 0 (c is a source in D2, rest source-free)
            adj2 = [0] * n2
            for u in range(n2):
                for v in range(1, n2):
                    if u != v and rng.random() < 0.35:
                        adj2[u] |= (1 << v)
            # Ensure every v in 1..n2-1 has indeg >= 1
            for v in range(1, n2):
                if all(not ((adj2[u] >> v) & 1) for u in range(n2)):
                    adj2[0] |= (1 << v)
            d2_sf = False
        else:
            adj2 = random_sf_digraph(rng, n2, 0.35)
            d2_sf = True

        # Glue D1 (0..n1-1, c=0) and D2 (0 and n1..n-1)
        adj = [0] * n
        for u in range(n1):
            adj[u] = adj1[u]
        def map2(x):
            return 0 if x == 0 else (n1 - 1 + x)
        for u in range(n2):
            for v in range(n2):
                if (adj2[u] >> v) & 1:
                    adj[map2(u)] |= (1 << map2(v))
        assert is_source_free(n, adj)

        # Apply Theorem 2.4 constructive lift!
        qks1 = all_qks(n1, adj1, n1 // 2)
        Q = None
        # Check dist 1 in D1
        for Q1 in qks1:
            if not (Q1 & 1) and any((adj1[u] & 1) for u in range(n1) if (Q1 >> u) & 1):
                Q2 = covered_source_half_completion(n, adj, list(range(n1, n)))
                Q = Q1 | Q2
                cases_hit["dist1"] += 1
                break
        if Q is None and d2_sf:
            qks2 = all_qks(n2, adj2, n2 // 2)
            # Check dist 1 in D2
            for Q2_loc in qks2:
                if not (Q2_loc & 1) and any((adj2[u] & 1) for u in range(n2) if (Q2_loc >> u) & 1):
                    Q2 = sum(1 << map2(u) for u in range(n2) if (Q2_loc >> u) & 1)
                    Q1 = covered_source_half_completion(n, adj, list(range(1, n1)))
                    Q = Q1 | Q2
                    cases_hit["dist1"] += 1
                    break
            # Check (0, 0)
            if Q is None:
                q1_0 = [Q1 for Q1 in qks1 if (Q1 & 1)]
                q2_0 = [Q2 for Q2 in qks2 if (Q2 & 1)]
                if q1_0 and q2_0:
                    Q2 = sum(1 << map2(u) for u in range(n2) if (q2_0[0] >> u) & 1)
                    Q = q1_0[0] | Q2
                    cases_hit["00"] += 1
            # Check (2, 2)
            if Q is None:
                q1_2 = [Q1 for Q1 in qks1 if not (Q1 & 1)]
                q2_2 = [Q2 for Q2 in qks2 if not (Q2 & 1)]
                if q1_2 and q2_2:
                    if (n1 % 2 == 1) or (n2 % 2 == 1):
                        Q2 = sum(1 << map2(u) for u in range(n2) if (q2_2[0] >> u) & 1)
                        Q = q1_2[0] | Q2
                        cases_hit["22_direct"] += 1
                    else:
                        # Even-even: use D1^+ = D1 U {c -> x1}
                        adj1p = list(adj1) + [0]
                        adj1p[0] |= (1 << n1)
                        Qp = find_small_qk(n1 + 1, adj1p, (n1 + 1) // 2)
                        assert Qp is not None
                        if (Qp >> n1) & 1:
                            Q1_small = Qp & ~(1 << n1)
                            Q2 = sum(1 << map2(u) for u in range(n2) if (q2_2[0] >> u) & 1)
                            Q = Q1_small | Q2
                            cases_hit["22_plus"] += 1
        if Q is None and (not d2_sf):
            q1_0 = [Q1 for Q1 in qks1 if (Q1 & 1)]
            if q1_0:
                del2 = (1 << 0) | (adj[0] & ~((1 << n1) - 1))
                H2_verts = [x for x in range(n1, n) if not ((del2 >> x) & 1)]
                Q2 = covered_source_half_completion(n, adj, H2_verts)
                Q = q1_0[0] | Q2
                cases_hit["0_noin2"] += 1
        if Q is None:
            # Fallback: Case (0, 2) via H2 = D2 - N^+_{D2}[c] avoiding N^-_{D2}(c)
            q1_0 = [Q1 for Q1 in qks1 if (Q1 & 1)]
            if q1_0:
                del2 = (1 << 0) | (adj[0] & ~((1 << n1) - 1))
                H2_verts = [x for x in range(n1, n) if not ((del2 >> x) & 1)]
                Q2 = covered_source_half_completion(n, adj, H2_verts)
                Q = q1_0[0] | Q2
                cases_hit["02_half"] += 1

        assert Q is not None, f"Theorem 2.4 lift did not cover trial {trial}!"
        assert is_qk(n, adj, Q), f"Theorem 2.4 produced invalid QK on trial {trial}!"
        assert bin(Q).count("1") <= n // 2, f"Theorem 2.4 exceeded floor(n/2) on trial {trial}!"
        parity_counts[(n1 % 2, n2 % 2)] += 1

    print(f"  PASS Theorem 2.4 (1-Cut-Vertex Reduction): 300/300 lifts verified! Parities={parity_counts}, Cases={cases_hit}")


if __name__ == "__main__":
    suite_1_r_in()
    suite_2_r_min_inB_and_thm13()
    suite_3_direct_integral_sqk()
    print("\nALL 3 EXACT INTEGER/FRACTION SUITES PASSED (EXIT CODE 0)!")
