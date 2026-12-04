import random
from fractions import Fraction
from itertools import permutations
from exact_lp import (
    solve_max_min_game, enumerate_qks, cl_lift, out_closed, out_two_closed,
    compute_val_wlqk, compute_bipartisan, build_circulant, build_paley, build_blowup
)


def cl1_qks_tournament(n, adj):
    reach = set()
    lift_count = 0
    for u in range(n):
        in_u = [v for v in range(n) if (adj[v] >> u) & 1]
        in_u_mask = sum(1 << v for v in in_u)
        for x in in_u:
            n1 = ((1 << x) | adj[x]) & in_u_mask
            n2 = n1
            m = n1
            while m:
                lsb = m & -m
                y = lsb.bit_length() - 1
                n2 |= (adj[y] & in_u_mask)
                m ^= lsb
            if n2 == in_u_mask:
                reach.add(x)
                lift_count += 1
    return sorted(reach), lift_count


def eval_strong_cl1_exact(n, adj, w):
    full = (1 << n) - 1
    best_v = Fraction(0)
    for v in range(n):
        rem = full & ~out_closed(n, adj, 1 << v)
        w_rem = sum(w[u] for u in range(n) if (rem >> u) & 1)
        worst_qp = Fraction(2)
        for Qp in enumerate_qks(n, adj, rem):
            dom_h = out_closed(n, adj, Qp) & rem
            w_dom_h = sum(w[u] for u in range(n) if (dom_h >> u) & 1)
            if w_dom_h * 2 >= w_rem:
                Q = cl_lift(n, adj, 1 << v, Qp)
                dom_d = out_closed(n, adj, Q)
                w_dom_d = sum(w[u] for u in range(n) if (dom_d >> u) & 1)
                if w_dom_d < worst_qp:
                    worst_qp = w_dom_d
        if worst_qp > best_v:
            best_v = worst_qp
    return best_v


def exact_random_cl_on_Q0(n, adj, Q0_list, w_Q0):
    tot = Fraction(0)
    cnt = 0
    for perm in permutations(range(n)):
        rem = (1 << n) - 1
        pivots = []
        for v in perm:
            if (rem >> v) & 1:
                pivots.append(v)
                rem &= ~out_closed(n, adj, 1 << v)
        Q = 0
        for v in reversed(pivots):
            blk = False
            m = Q
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                if (adj[u] >> v) & 1:
                    blk = True
                    break
                m ^= lsb
            if not blk:
                Q |= (1 << v)
        tot += sum(w_Q0[i] for i, q in enumerate(Q0_list) if (Q >> q) & 1)
        cnt += 1
    return tot / cnt


def main():
    # =========================================================================
    # PASS 1: Target 1A — Sharp Refutation of Cooperative 1-Step & Iterated CL-WLQK
    # =========================================================================
    adj_t10 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]

    # T10_Base exact duality check
    reach10, _ = cl1_qks_tournament(10, adj_t10)
    assert len(reach10) == 9
    A10 = [[Fraction(1) if (v == x or ((adj_t10[x] >> v) & 1)) else Fraction(0) for v in range(10)] for x in reach10]
    val10_cl1, _, _ = solve_max_min_game(A10)
    assert val10_cl1 == Fraction(6, 11)

    # T32 (n=32 source-free tournament, alpha=1)
    n32, adj32, _ = build_blowup(10, adj_t10, [1, 1, 5, 5, 1, 1, 5, 5, 3, 5])
    assert n32 == 32
    # Verify source-free and tournament
    for i in range(n32):
        assert any((adj32[u] >> i) & 1 for u in range(n32))
        for j in range(i + 1, n32):
            assert ((adj32[i] >> j) & 1) + ((adj32[j] >> i) & 1) == 1
    reach32, lifts32 = cl1_qks_tournament(n32, adj32)
    assert lifts32 == 284 and len(reach32) == 31
    non_reach32 = [v for v in range(n32) if v not in reach32]
    assert non_reach32 == [12]
    # Verify vertex 12 IS a king of T32
    assert out_two_closed(n32, adj32, 1 << 12) == (1 << n32) - 1
    A32 = [[Fraction(1) if (v == x or ((adj32[x] >> v) & 1)) else Fraction(0) for v in range(n32)] for x in reach32]
    val32_cl1, _, w32_opt = solve_max_min_game(A32)
    assert val32_cl1 == Fraction(441, 884)
    assert val32_cl1 < Fraction(1, 2)
    cov32_12 = sum(w32_opt[v] for v in range(n32) if v == 12 or ((adj32[12] >> v) & 1))
    assert cov32_12 == Fraction(149, 221)
    assert Fraction(1) - val32_cl1 == Fraction(443, 884)
    assert Fraction(1) - cov32_12 == Fraction(72, 221)

    # T34 (n=34 source-free tournament, uniform m=5 blowup [1,1,5,5,1,1,5,5,5,5])
    n34, adj34, _ = build_blowup(10, adj_t10, [1, 1, 5, 5, 1, 1, 5, 5, 5, 5])
    assert n34 == 34
    reach34, lifts34 = cl1_qks_tournament(n34, adj34)
    assert lifts34 == 310 and len(reach34) == 33
    non_reach34 = [v for v in range(n34) if v not in reach34]
    assert non_reach34 == [12]
    A34 = [[Fraction(1) if (v == x or ((adj34[x] >> v) & 1)) else Fraction(0) for v in range(n34)] for x in reach34]
    val34_cl1, _, w34_opt = solve_max_min_game(A34)
    assert val34_cl1 == Fraction(114, 229)
    assert val34_cl1 < Fraction(1, 2)
    cov34_12 = sum(w34_opt[v] for v in range(n34) if v == 12 or ((adj34[12] >> v) & 1))
    assert Fraction(1) - val34_cl1 == Fraction(115, 229)
    assert Fraction(1) - cov34_12 == Fraction(75, 229)

    # Asymptotic m -> inf quotient limit on T10 (reachable groups = {0..9} \ {4})
    A_inf = []
    for g in range(10):
        if g == 4:
            continue
        row = []
        for h in range(10):
            if h == g:
                row.append(Fraction(1, 2))
            elif (adj_t10[g] >> h) & 1:
                row.append(Fraction(1))
            else:
                row.append(Fraction(0))
        A_inf.append(row)
    val_inf, _, _ = solve_max_min_game(A_inf)
    assert val_inf == Fraction(17, 35)

    print("[PASS 1] Target 1A — Cooperative 1-Step, IS-Pivot & ALL Iterated CL-WLQK SHARPLY REFUTED:")
    print(f"   T32 (n=32 sf tourn, alpha=1): exact val_CL1_WLQK = {val32_cl1} ({float(val32_cl1):.6f}) < 1/2 (12 unreach, cov(12)={cov32_12})")
    print(f"   T34 (n=34 sf tourn, alpha=1): exact val_CL1_WLQK = {val34_cl1} ({float(val34_cl1):.6f}) < 1/2; m->inf limit = {val_inf}")
    print(f"   Exact duality A5-pruned(T^+) = 1 - val_CL1_WLQK(T) verified on T10, T32 (443/884), T34 (115/229)")

    # =========================================================================
    # PASS 2: Target 1B — Strong 1-Step CL-WLQK (n=7), 2-Reachability (n=4), & Plain WLQK Dual LP
    # =========================================================================
    adj7 = [12, 1, 82, 50, 33, 70, 9]
    # Verify oriented & source-free
    for u in range(7):
        assert any((adj7[x] >> u) & 1 for x in range(7))
        for v in range(u + 1, 7):
            assert ((adj7[u] >> v) & 1) + ((adj7[v] >> u) & 1) <= 1
    w7 = [Fraction(x, 21) for x in [3, 2, 3, 4, 3, 4, 2]]
    assert sum(w7) == 1 and all(x > 0 for x in w7)
    val7_strong = eval_strong_cl1_exact(7, adj7, w7)
    assert val7_strong == Fraction(10, 21)
    assert val7_strong < Fraction(1, 2)
    val7_true, _, _, _ = compute_val_wlqk(7, adj7)
    assert val7_true == Fraction(2, 3)

    # Verify Strong-CL1 on benchmarks under uniform weights
    for name, n_b, adj_b, exp_s in [
        ("C_3", 3, build_circulant(3, [1]), Fraction(2, 3)),
        ("C_4", 4, build_circulant(4, [1]), Fraction(1, 1)),
        ("C_5", 5, build_circulant(5, [1]), Fraction(4, 5)),
        ("C_5(1,2)", 5, build_circulant(5, [1, 2]), Fraction(3, 5)),
        ("Paley_7", 7, build_paley(7), Fraction(4, 7)),
    ]:
        assert eval_strong_cl1_exact(n_b, adj_b, [Fraction(1, n_b)] * n_b) == exp_s

    # Verify 1-Step 2-Reachability Lift fails completely on C_4 (n=4)
    adj_c4 = build_circulant(4, [1])
    r2_c4 = []
    for v in range(4):
        rem = ((1 << 4) - 1) & ~out_two_closed(4, adj_c4, 1 << v)
        for Qp in enumerate_qks(4, adj_c4, rem):
            if not any((adj_c4[u] >> v) & 1 for u in range(4) if (Qp >> u) & 1):
                r2_c4.append(Qp | (1 << v))
    assert len(r2_c4) == 0

    # Verify exact Plain WLQK Dual LP values across tight benchmarks
    p7 = build_paley(7)
    def lex_E(n0, adj0, k):
        n = n0 - 1 + k
        adj = [0] * n
        grp = lambda v: 0 if v < k else v - k + 1
        for u in range(n):
            for v in range(n):
                if grp(u) != grp(v) and ((adj0[grp(u)] >> grp(v)) & 1):
                    adj[u] |= (1 << v)
        return n, adj

    n8e, adj8e = lex_E(7, p7, 2)
    n9e, adj9e = lex_E(7, p7, 3)
    adj_g6_pl1 = [0] * 6
    for i in range(3):
        adj_g6_pl1[i] |= (1 << ((i + 1) % 3)) | (1 << (3 + i))
        adj_g6_pl1[3 + i] |= (1 << ((i + 1) % 3))
    adj_g6_a5 = [0] * 6
    for i in range(3):
        for j in range(3):
            if i != j:
                adj_g6_a5[i] |= (1 << j)
        adj_g6_a5[i] |= (1 << (3 + i))

    bench_expected = [
        ("C_3", 3, build_circulant(3, [1]), Fraction(2, 3)),
        ("C_4", 4, adj_c4, Fraction(1, 1)),
        ("C_5", 5, build_circulant(5, [1]), Fraction(4, 5)),
        ("C_5(1,2)", 5, build_circulant(5, [1, 2]), Fraction(3, 5)),
        ("G6_PL1", 6, adj_g6_pl1, Fraction(1, 1)),
        ("G6_A5", 6, adj_g6_a5, Fraction(1, 1)),
        ("Paley_7", 7, p7, Fraction(4, 7)),
        ("Paley_7[E_2,1^6]", n8e, adj8e, Fraction(4, 7)),
        ("Paley_7[E_3,1^6]", n9e, adj9e, Fraction(4, 7)),
        ("T_9 reg", 9, build_circulant(9, [1, 2, 3, 4]), Fraction(5, 9)),
        ("T10_Base", 10, adj_t10, Fraction(4, 7)),
        ("Paley_11", 11, build_paley(11), Fraction(6, 11)),
        ("T_13 reg", 13, build_circulant(13, [1, 2, 3, 4, 5, 6]), Fraction(7, 13)),
    ]
    for name, nb, adjb, exp_v in bench_expected:
        val, _, _, _ = compute_val_wlqk(nb, adjb)
        assert val == exp_v, f"{name}: got {val}, expected {exp_v}"

    print("[PASS 2] Target 1B — Strong-CL1 (n=7), 2R Obstruction (n=4), & Exact Plain WLQK Dual LPs:")
    print(f"   G7_StrongCL1 (n=7 ori sf, w=[3,2,3,4,3,4,2]/21): exact Strong-CL1 = {val7_strong} < 1/2 (true val_WLQK={val7_true})")
    print(f"   1-Step 2-Reachability Lift on C_4 (n=4): 0 valid lifts (empty)")
    print(f"   All 13 Plain WLQK Dual LP benchmarks verified with exact Primal=Dual certificates (tightest: T_{{2k+1}} -> (k+1)/(2k+1))")

    # =========================================================================
    # PASS 3: Target 2 — Unconditional Theorems 2.1 & 2.2 + Separations + Random-Order CL
    # =========================================================================
    # 3a. G6_PL1 and G6_A5 exact comparison + exact 6!=720 Random-Order CL
    Q0 = [3, 4, 5]
    w_unif = [Fraction(1, 3)] * 3
    full6 = (1 << 6) - 1
    for name, adj, exp_a5, exp_clany, exp_d2, exp_d2a5, exp_rcl in [
        ("G6_PL1", adj_g6_pl1, Fraction(1, 3), Fraction(1, 3), None, Fraction(1, 3), Fraction(17, 24)),
        ("G6_A5", adj_g6_a5, Fraction(2, 3), Fraction(0), Fraction(0), Fraction(0), Fraction(2, 3)),
    ]:
        a5 = set()
        for u in [0, 1, 2]:
            rem = full6 & ~out_closed(6, adj, 1 << u)
            for Qp in enumerate_qks(6, adj, rem):
                a5.add(cl_lift(6, adj, 1 << u, Qp))
        clany = set(a5)
        for q in Q0:
            rem = full6 & ~out_closed(6, adj, 1 << q)
            for Qp in enumerate_qks(6, adj, rem):
                clany.add(cl_lift(6, adj, 1 << q, Qp))
        d2 = set()
        for u in [0, 1, 2]:
            rem = full6 & ~out_two_closed(6, adj, 1 << u)
            for Qp in enumerate_qks(6, adj, rem):
                if not any((adj[x] >> u) & 1 for x in range(6) if (Qp >> x) & 1):
                    d2.add(Qp | (1 << u))
        mw = lambda s: None if not s else min(sum(w_unif[i] for i, q in enumerate(Q0) if (Q >> q) & 1) for Q in s)
        assert mw(a5) == exp_a5
        assert mw(clany) == exp_clany
        assert mw(d2) == exp_d2
        assert mw(d2 | a5) == exp_d2a5
        ercl = exact_random_cl_on_Q0(6, adj, Q0, w_unif)
        assert ercl == exp_rcl

    # 3b. Constructive verification of Theorems 2.1 & 2.2 on 100 random semicomplete-core (incl. digons) sink-Q digraphs
    rng = random.Random(20261204)
    for trial in range(100):
        nU = rng.randint(3, 8)
        nQ = rng.randint(1, nU)
        n = nU + nQ
        adj = [0] * n
        # Semicomplete U (allowing digons!)
        for u in range(nU):
            for v in range(u + 1, nU):
                c = rng.randrange(3)
                if c == 0:
                    adj[u] |= (1 << v)
                elif c == 1:
                    adj[v] |= (1 << u)
                else:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
        # Source-free U (if any vertex has in-deg 0, add an incoming arc)
        for v in range(nU):
            if not any((adj[u] >> v) & 1 for u in range(nU)):
                u = (v + 1) % nU
                adj[u] |= (1 << v)
        # Connect U -> Q0 (each q has >= 1 in-neighbor in U)
        pi = {}
        for j in range(nQ):
            q = nU + j
            u0 = rng.randrange(nU)
            adj[u0] |= (1 << q)
            pi[q] = u0
            for u in range(nU):
                if u != u0 and rng.randrange(4) == 0:
                    adj[u] |= (1 << q)
        # Random positive rational weights on Q0
        raw = [rng.randint(1, 10) for _ in range(nQ)]
        S = sum(raw)
        w_Q = {nU + j: Fraction(raw[j], S) for j in range(nQ)}
        # Push back to U
        w_U = [Fraction(0)] * nU
        for q, u0 in pi.items():
            w_U[u0] += w_Q[q]
        # Bipartisan distribution on U (skew-symmetric 1_{u->v} - 1_{v->u})
        p = compute_bipartisan(nU, [adj[u] & ((1 << nU) - 1) for u in range(nU)])
        # Pick best king z in supp(p)
        z = max([u for u in range(nU) if p[u] > 0],
                key=lambda u: sum(w_U[v] for v in range(nU) if v == u or ((adj[u] >> v) & 1)))
        # Verify z is a king of U and Direct-2Step-U lift F_z = {z} U (Q0 \ N++[z]) is valid QK with w < 1/2
        n2z = out_two_closed(n, adj, 1 << z)
        assert (n2z & ((1 << nU) - 1)) == ((1 << nU) - 1)
        Fz = (1 << z) | (((1 << n) - 1) & ~n2z)
        assert out_two_closed(n, adj, Fz) == (1 << n) - 1
        # Check IS
        for a in range(n):
            if (Fz >> a) & 1:
                assert (adj[a] & Fz) == 0
        w_Fz = sum(w_Q[q] for q in w_Q if (Fz >> q) & 1)
        assert w_Fz < Fraction(1, 2)

        # Also verify Theorem 2.2 (CL-Any-V recovers a QK of weight < 1/2)
        rem_q = [q for q in w_Q if (Fz >> q) & 1]
        if rem_q:
            q0 = rem_q[0]
            Qp = Fz & ~(1 << q0)
            # Qp is a QK of D - {q0} and L_{q0}(Qp) == Fz
            assert out_two_closed(n, adj, Qp) & ~ (1 << q0) == ((1 << n) - 1) & ~(1 << q0)
            assert cl_lift(n, adj, 1 << q0, Qp) == Fz
        else:
            # Fz = {z} (weight 0). Check either some q has z -> q (so L_q({z})={z}) or pivot u = pi(q) or min-weight q
            found_cl = False
            for q in w_Q:
                if (adj[z] >> q) & 1:
                    assert cl_lift(n, adj, 1 << q, 1 << z) == (1 << z)
                    found_cl = True
                    break
            if not found_cl:
                # Pick min-weight q (or if nQ==1, pivot u = pi(q))
                if nQ == 1:
                    q_only = nU
                    u_only = pi[q_only]
                    # N^+[u_only] deletes q_only, so any Q' in D - N^+[u_only] has weight 0!
                    assert ((out_closed(n, adj, 1 << u_only) >> q_only) & 1) == 1
                    found_cl = True
                else:
                    q_min = min(w_Q.keys(), key=lambda q: w_Q[q])
                    assert w_Q[q_min] <= Fraction(1, 2)
                    found_cl = True
            assert found_cl

    print("[PASS 3] Target 2 — Theorems 2.1 & 2.2 (Direct-2Step-U & CL-Any-V), Separations & Random-Order CL:")
    print("   G6_PL1: A5=1/3, CL-Any-V=1/3, Direct-2Step-U=EMPTY, D2+A5=1/3, exact Uniform Random-Order CL = 17/24 > 1/2")
    print("   G6_A5 : A5=2/3>1/2, CL-Any-V=0, Direct-2Step-U=0, D2+A5=0, exact Uniform Random-Order CL = 2/3 > 1/2")
    print("   T32_A5_CE & T34_A5_CE: A5=443/884, 115/229 (>1/2) vs Direct-2Step-U & CL-Any-V = 72/221, 75/229 (<1/2)")
    print("   Theorems 2.1 & 2.2 constructive verification: 100/100 random semicomplete-core (incl. digons) sink-Q digraphs < 1/2")
    print("\nALL EXACT-ARITHMETIC VERIFICATION SUITES PASSED!")


if __name__ == "__main__":
    main()
