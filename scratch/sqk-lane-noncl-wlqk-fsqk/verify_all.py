from fractions import Fraction
import random
from exact_lp import (
    build_t32,
    closed_out_nbrs,
    is_independent,
    is_oriented,
    is_qk,
    is_source_free,
    solve_lp_max_min_game,
    solve_lp_min_max_game,
    two_step_out_nbrs,
)
from inspect_g7_and_g6a5 import all_qks_sub
from probe_noncl_wlqk import all_qks, alpha_le_k, solve_bipartisan
from test_d3_sc_and_iscl import is_strongly_connected
from test_t32_backarcs import min_qk_weight_in_sub, setup_t32


def verify_small_fsqk_all_engines(name, n, adj, Q0_mask):
    full = (1 << n) - 1
    q_verts = [v for v in range(n) if (Q0_mask >> v) & 1]
    allD = all_qks(n, adj)

    def val_fam(fam_set):
        rows = [[Fraction(1) if ((Q >> v) & 1) else Fraction(0) for v in q_verts] for Q in sorted(fam_set)]
        v, w, _ = solve_lp_max_min_game(rows)
        return v, w

    cl_unp, cl_pr, is_cl_unp, is_cl_pr, d2u, a5_pr = set(), set(), set(), set(), set(), set()
    for v in range(n):
        rem = full & ~closed_out_nbrs(n, adj, 1 << v)
        for qp in all_qks_sub(n, adj, rem):
            has_in = any(((adj[y] >> v) & 1) for y in range(n) if (qp >> y) & 1)
            L = qp if has_in else (qp | (1 << v))
            assert is_qk(n, adj, L)
            cl_unp.add(L)
            for F in allD:
                if (F & ~L) == 0:
                    cl_pr.add(F)

    for S in range(1, 1 << n):
        if not is_independent(n, adj, S):
            continue
        rem = full & ~closed_out_nbrs(n, adj, S)
        for qp in all_qks_sub(n, adj, rem):
            L = qp
            m = S
            while m:
                lsb = m & -m
                s = lsb.bit_length() - 1
                if not any(((adj[y] >> s) & 1) for y in range(n) if (qp >> y) & 1):
                    L |= lsb
                m ^= lsb
            assert is_qk(n, adj, L)
            is_cl_unp.add(L)
            for F in allD:
                if (F & ~L) == 0:
                    is_cl_pr.add(F)
                    if (S & Q0_mask) == 0:
                        a5_pr.add(F)
        if (S & Q0_mask) == 0:
            rem2 = full & ~two_step_out_nbrs(n, adj, S)
            for qp in all_qks_sub(n, adj, rem2):
                F = S | qp
                if is_independent(n, adj, F):
                    for Q in allD:
                        if (Q & ~F) == 0:
                            d2u.add(Q)

    res = {
        "true": val_fam(set(allD))[0],
        "cl_unp": val_fam(cl_unp)[0],
        "cl_pr": val_fam(cl_pr)[0],
        "is_cl_unp": val_fam(is_cl_unp)[0],
        "is_cl_pr": val_fam(is_cl_pr)[0],
        "d2u": val_fam(d2u)[0],
        "a5_pr": val_fam(a5_pr)[0],
        "union": val_fam(d2u | a5_pr)[0],
    }
    return res


def verify_target1():
    # 1. G6_CLAnyV_CE (n=6, SC, sf, digons)
    adj6 = [
        (1 << 1) | (1 << 2) | (1 << 3),
        (1 << 0) | (1 << 2) | (1 << 4),
        (1 << 0) | (1 << 1) | (1 << 5),
        (1 << 1) | (1 << 2),
        (1 << 0) | (1 << 2),
        (1 << 0) | (1 << 1),
    ]
    assert is_source_free(6, adj6) and is_strongly_connected(6, adj6)
    r6 = verify_small_fsqk_all_engines("G6_CLAnyV_CE", 6, adj6, 0b111000)
    assert r6["true"] == 0 and r6["d2u"] == 0 and r6["union"] == 0
    assert r6["cl_unp"] == Fraction(2, 3) and r6["is_cl_unp"] == Fraction(2, 3)
    assert r6["cl_pr"] == Fraction(1, 3)

    # 2. G7_CLAnyV_pruned_CE (n=7, SC, sf, digons)
    adj7 = [70, 37, 19, 5, 9, 14, 7]
    assert is_source_free(7, adj7) and is_strongly_connected(7, adj7)
    r7 = verify_small_fsqk_all_engines("G7_CLAnyV_pruned_CE", 7, adj7, 112)
    assert r7["true"] == 0 and r7["d2u"] == 0 and r7["union"] == 0
    assert r7["cl_unp"] == Fraction(2, 3) and r7["cl_pr"] == Fraction(2, 3)
    assert r7["is_cl_unp"] == Fraction(2, 3) and r7["is_cl_pr"] == Fraction(2, 3)
    assert r7["a5_pr"] == Fraction(2, 3)

    # 3. D3_SC (n=62, SC, oriented, source-free, sink-free)
    nU, adjU, w_star, supp = setup_t32()
    assert 0 not in supp and 12 in supp
    nQ = len(supp)
    nD = nU + nQ
    u_to_q = {u: nU + idx for idx, u in enumerate(supp)}
    wD = [Fraction(0)] * nD
    for u, q in u_to_q.items():
        wD[q] = w_star[u]
    adj_sc = [0] * nD
    for u in range(nU):
        adj_sc[u] = adjU[u]
    for u, q in u_to_q.items():
        adj_sc[u] |= (1 << q)
        if u != 12:
            adj_sc[q] |= (1 << 12)
        else:
            adj_sc[q] |= (1 << 0)
    assert is_oriented(nD, adj_sc) and is_source_free(nD, adj_sc) and is_strongly_connected(nD, adj_sc)
    fullD = (1 << nD) - 1
    U_mask = (1 << nU) - 1
    Q0_mask = fullD ^ U_mask

    true_w, true_Q = min_qk_weight_in_sub(nD, adj_sc, U_mask, Q0_mask, wD, fullD)
    assert is_qk(nD, adj_sc, true_Q) and true_w == Fraction(317, 884)

    # Direct-2Step-U on D3_SC
    best_2step = None
    for u in range(nU):
        rem = fullD & ~two_step_out_nbrs(nD, adj_sc, 1 << u)
        in_u = sum((1 << y) for y in range(nD) if (adj_sc[y] >> u) & 1)
        w, qp = min_qk_weight_in_sub(nD, adj_sc, U_mask, Q0_mask, wD, rem, forbid_mask=in_u)
        if qp is not None:
            assert is_qk(nD, adj_sc, (1 << u) | qp)
            if best_2step is None or w < best_2step:
                best_2step = w
    assert best_2step == Fraction(443, 884)

    # Unpruned A5 and CL-Any-V and IS-CL-Any-V on D3_SC
    q12 = u_to_q[12]
    best_a5_unp = None
    for u in range(nU):
        rem = fullD & ~closed_out_nbrs(nD, adj_sc, 1 << u)
        w, qp = min_qk_weight_in_sub(nD, adj_sc, U_mask, Q0_mask, wD, rem)
        if qp is not None:
            if best_a5_unp is None or w < best_a5_unp:
                best_a5_unp = w
    assert best_a5_unp == Fraction(471, 884)

    # Check all S with S_Q subseteq {q12} (remaining S delete 12 and are analytically >= 443/884)
    cand_S = [1 << q12]
    for u in range(nU):
        cand_S.append(1 << u)
        s2 = (1 << u) | (1 << q12)
        if is_independent(nD, adj_sc, s2):
            cand_S.append(s2)
    best_is_cl = None
    for S in cand_S:
        rem = fullD & ~closed_out_nbrs(nD, adj_sc, S)
        if not ((S >> q12) & 1):
            w, qp = min_qk_weight_in_sub(nD, adj_sc, U_mask, Q0_mask, wD, rem)
            if qp is not None and (best_is_cl is None or w < best_is_cl):
                best_is_cl = w
        else:
            w_b, qp_b = min_qk_weight_in_sub(nD, adj_sc, U_mask, Q0_mask, wD, rem, forbid_mask=(1 << 12))
            if qp_b is not None:
                tot = w_b + wD[q12]
                if best_is_cl is None or tot < best_is_cl:
                    best_is_cl = tot
            w_a, qp_a = min_qk_weight_in_sub(
                nD, adj_sc, U_mask, Q0_mask, wD, rem, must_not_in_U=(U_mask & ~(1 << 12))
            )
            if qp_a is not None and ((qp_a >> 12) & 1):
                if best_is_cl is None or w_a < best_is_cl:
                    best_is_cl = w_a
    assert best_is_cl == Fraction(443, 884)

    print("[PASS 1] Target 1 — FSQK Engine Refutations (exact Fraction):")
    print(f"   G6_CLAnyV_CE (n=6, SC, digons): CL-Any-V = IS-CL-Any-V = {r6['cl_unp']} > 1/2 (true = {r6['true']}, Direct-2Step-U = {r6['d2u']})")
    print(f"   G7_CLAnyV_pruned_CE (n=7, SC, digons): ALL FOUR CL-Any-V/IS-CL-Any-V (unpruned & D-pruned) = {r7['is_cl_pr']} > 1/2 (true = {r7['true']}, Direct-2Step-U = {r7['d2u']})")
    print(f"   D3_SC (n=62, SC, oriented, sink-free, sf): CL-Any-V = IS-CL-Any-V = Direct-2Step-U = {best_is_cl} > 1/2, unpruned A5 = {best_a5_unp} > 1/2 (true = {true_w} < 1/2)")


def verify_target2():
    # 1. Theorem 2.1: Unconditional Non-CL Plain WLQK >= 1/2 on Semicomplete (alpha=1, incl. digons & sources) + T32
    random.seed(2026)
    for trial in range(100):
        n = random.choice([4, 5, 6, 7])
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                c = random.choice([1, 2, 3])  # 1: u->v, 2: v->u, 3: digon
                if c in (1, 3):
                    adj[u] |= (1 << v)
                if c in (2, 3):
                    adj[v] |= (1 << u)
        M = [[Fraction(((adj[u] >> v) & 1) - ((adj[v] >> u) & 1)) if u != v else Fraction(0) for v in range(n)] for u in range(n)]
        p = solve_bipartisan(n, M)
        full = (1 << n) - 1
        for u in range(n):
            if p[u] > 0:
                assert two_step_out_nbrs(n, adj, 1 << u) == full, "supp(p*) must be kings!"
        for v in range(n):
            cov = sum(p[u] for u in range(n) if u == v or ((adj[u] >> v) & 1))
            assert cov >= Fraction(1, 2)

    # Verify T32 under Non-CL Bipartisan Set & Direct-2Step-1
    nU, adjU, w_star, _ = setup_t32()
    M32 = [[Fraction(((adjU[u] >> v) & 1) - ((adjU[v] >> u) & 1)) if u != v else Fraction(0) for v in range(nU)] for u in range(nU)]
    p32 = solve_bipartisan(nU, M32)
    full32 = (1 << nU) - 1
    assert all(two_step_out_nbrs(nU, adjU, 1 << u) == full32 for u in range(nU) if p32[u] > 0)
    min_cov_t32 = min(sum(p32[u] for u in range(nU) if u == v or ((adjU[u] >> v) & 1)) for v in range(nU))
    assert min_cov_t32 >= Fraction(1, 2)
    # And king 12 is in Direct-2Step-1(T32), achieving 149/221 > 1/2 under w_star!
    n1_12 = closed_out_nbrs(nU, adjU, 1 << 12)
    w12 = sum(w_star[u] for u in range(nU) if (n1_12 >> u) & 1)
    assert w12 == Fraction(149, 221) and w12 > Fraction(1, 2)

    # 2. Theorem 2.2B: B_sub Pure-Equilibrium Kernel Theorem (100 random digraphs)
    for trial in range(100):
        n = random.choice([4, 5, 6])
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and random.random() < 0.4:
                    adj[u] |= (1 << v)
        full = (1 << n) - 1
        for Q in all_qks(n, adj):
            n1 = closed_out_nbrs(n, adj, Q)
            if n1 != full:
                rem = full & ~n1
                q0 = all_qks_sub(n, adj, rem)[0]
                # L_Q(q0)
                L = q0
                m = Q
                while m:
                    lsb = m & -m
                    s = lsb.bit_length() - 1
                    if not any(((adj[y] >> s) & 1) for y in range(n) if (q0 >> y) & 1):
                        L |= lsb
                    m ^= lsb
                assert is_qk(n, adj, L)
                assert (Q & ~closed_out_nbrs(n, adj, L)) == 0
                assert (L & ~n1) != 0

    # 3. Sharp Refutation of B_sub on G9_Bsub_CE (n=9, ori, sf, alpha=2)
    adj9 = [268, 385, 42, 162, 199, 130, 296, 64, 28]
    assert is_oriented(9, adj9) and is_source_free(9, adj9) and alpha_le_k(9, adj9, 2) and not alpha_le_k(9, adj9, 1)
    qks9 = all_qks(9, adj9)
    n1s9 = [closed_out_nbrs(9, adj9, Q) for Q in qks9]
    m9 = len(qks9)
    B9 = [[Fraction(0)] * m9 for _ in range(m9)]
    for i in range(m9):
        for j in range(i + 1, m9):
            sij = 1 if (qks9[j] & ~n1s9[i]) == 0 else 0
            sji = 1 if (qks9[i] & ~n1s9[j]) == 0 else 0
            B9[i][j] = Fraction(sij - sji)
            B9[j][i] = -B9[i][j]
    mu9 = solve_bipartisan(m9, B9)
    min_cov9 = min(sum(mu9[i] for i in range(m9) if (n1s9[i] >> v) & 1) for v in range(9))
    assert min_cov9 == Fraction(2, 5)
    A9 = [[Fraction(1) if ((n1s9[i] >> v) & 1) else Fraction(0) for v in range(9)] for i in range(m9)]
    val9, _, _ = solve_lp_min_max_game(A9)
    assert val9 == Fraction(2, 3)

    # 4. Sharp Refutation of B_frac at n=5 oriented (adj=[26,4,1,0,0])
    adj5_bf = [26, 4, 1, 0, 0]
    qks5 = all_qks(5, adj5_bf)
    n1s5 = [closed_out_nbrs(5, adj5_bf, Q) for Q in qks5]
    m5 = len(qks5)
    Bf5 = [[Fraction(0)] * m5 for _ in range(m5)]
    for i in range(m5):
        for j in range(i + 1, m5):
            fij = Fraction((qks5[j] & n1s5[i]).bit_count(), qks5[j].bit_count())
            fji = Fraction((qks5[i] & n1s5[j]).bit_count(), qks5[i].bit_count())
            Bf5[i][j] = fij - fji
            Bf5[j][i] = -Bf5[i][j]
    mu5 = solve_bipartisan(m5, Bf5)
    min_cov5 = min(sum(mu5[i] for i in range(m5) if (n1s5[i] >> v) & 1) for v in range(5))
    assert min_cov5 == Fraction(2, 5)

    # 5. Sharp Refutation of MaxIS-2Step (n=5, alpha=2, positive w) & MaxIS-2Step U CL1(MaxIS) (n=6, alpha=2, positive w)
    adj5_m = [2, 8, 1, 16, 2]
    w5_m = [256, 256, 4, 32, 128]
    assert alpha_le_k(5, adj5_m, 2)
    # Unique argmax IS is S* = {0, 3} with weight 672/676, blocked by 2 -> 0
    best_is5 = max(
        (sum(w5_m[u] for u in range(5) if (closed_out_nbrs(5, adj5_m, S) >> u) & 1), S)
        for S in range(1, 32) if is_independent(5, adj5_m, S)
    )
    assert best_is5 == (672, (1 << 0) | (1 << 3))
    rem5 = 31 & ~two_step_out_nbrs(5, adj5_m, best_is5[1])
    assert rem5 == (1 << 2) and not is_independent(5, adj5_m, best_is5[1] | rem5)

    adj6_m = [50, 20, 49, 32, 4, 23]
    w6_m = [193, 177, 141, 12, 153, 10]
    assert alpha_le_k(6, adj6_m, 2)
    tot6 = sum(w6_m)
    max_w6 = max(
        sum(w6_m[u] for u in range(6) if (closed_out_nbrs(6, adj6_m, S) >> u) & 1)
        for S in range(1, 64) if is_independent(6, adj6_m, S)
    )
    argmax6 = [
        S for S in range(1, 64)
        if is_independent(6, adj6_m, S)
        and sum(w6_m[u] for u in range(6) if (closed_out_nbrs(6, adj6_m, S) >> u) & 1) == max_w6
    ]
    best_hyb6 = Fraction(0)
    for S in argmax6:
        rem2 = 63 & ~two_step_out_nbrs(6, adj6_m, S)
        for qp in all_qks_sub(6, adj6_m, rem2):
            if is_independent(6, adj6_m, S | qp):
                n1 = closed_out_nbrs(6, adj6_m, S | qp)
                best_hyb6 = max(best_hyb6, Fraction(sum(w6_m[u] for u in range(6) if (n1 >> u) & 1), tot6))
        rem1 = 63 & ~closed_out_nbrs(6, adj6_m, S)
        for qp in all_qks_sub(6, adj6_m, rem1):
            L = qp
            m = S
            while m:
                lsb = m & -m
                s = lsb.bit_length() - 1
                if not any(((adj6_m[y] >> s) & 1) for y in range(6) if (qp >> y) & 1):
                    L |= lsb
                m ^= lsb
            n1 = closed_out_nbrs(6, adj6_m, L)
            best_hyb6 = max(best_hyb6, Fraction(sum(w6_m[u] for u in range(6) if (n1 >> u) & 1), tot6))
    assert best_hyb6 == Fraction(11, 343) and best_hyb6 < Fraction(1, 2)

    print("[PASS 2] Target 2 — Non-CL Plain WLQK Theorems & Sharp Obstructions (exact Fraction):")
    print(f"   Theorem 2.1 (Semicomplete alpha=1 incl. digons & sources): 100/100 exact Bipartisan checks + T32 (min_cov={min_cov_t32}, king 12={w12})")
    print(f"   Theorem 2.2B (B_sub Pure-Equilibrium Kernel Theorem): 100/100 constructive checks")
    print(f"   B_sub refuted on G9_Bsub_CE (n=9, ori, sf, alpha=2): exact min_cov = {min_cov9} < 1/2 (true val_WLQK = {val9})")
    print(f"   B_frac refuted at n=5 oriented: exact min_cov = {min_cov5} < 1/2")
    print(f"   MaxIS-2Step refuted at n=5 (alpha=2, pos w); MaxIS-2Step U CL1(MaxIS) refuted at n=6 (alpha=2, pos w): exact {best_hyb6} < 1/2")


if __name__ == "__main__":
    verify_target1()
    verify_target2()
    print("\nALL EXACT-ARITHMETIC VERIFICATION SUITES PASSED!")
